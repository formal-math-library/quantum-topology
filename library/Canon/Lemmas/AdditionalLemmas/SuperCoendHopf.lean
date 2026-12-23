import Canon.Lemmas.AdditionalLemmas.SuperCoend

/-!
# The Hopf superalgebra of a super fibre functor

If the category is rigid and the characteristic is not two, the coend `H` of a functor `F` to super
vector spaces is a supercommutative Hopf algebra in super vector spaces, and the parity `z` of `F`
is a parity element of it. The coproduct of a generator `[φ ⊗ x]` is `∑ [φ ⊗ e i] ⊗ [e i* ⊗ x]` for
any basis `e`. Its antipode is `± [x ⊗ φ]`, where `φ` is a vector and `x` a functional on the value
of `F` at the dual object.

* `AdditionalLemmas.SuperFiberFunctor.coendRing`, `coendAlgebra`, `coendCoalgebra`, `coendGradedAlgebra`:
  the structures on `H`.
* `AdditionalLemmas.SuperFiberFunctor.hopfSuperalgebra`: `H` is a Hopf superalgebra.
* `AdditionalLemmas.SuperFiberFunctor.exists_parityElement`: `z` is a parity element.
-/

open CategoryTheory MonoidalCategory DirectSum TensorProduct

universe w v u

variable {k : Type w} [Field k]

noncomputable section

namespace AdditionalLemmas.SuperFiberFunctor

/-- The coevaluation in terms of any finite basis. -/
theorem coevaluation_eq_sum {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) :
    coevaluation k V 1 = ∑ i, b i ⊗ₜ[k] b.coord i := by
  apply ((TensorProduct.comm k _ _).trans (dualTensorHomEquiv k V V)).injective
  rw [coevaluation_apply_one]
  ext v
  have h := (Module.Basis.ofVectorSpace k V).sum_repr v
  simpa [dualTensorHomEquiv, b.sum_repr] using h

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] (F : SuperFiberFunctor k C)

/-- The comultiplication of `H` on a generator. -/
theorem coendComul_mk {X : C} {ι : Type*} [Fintype ι] (b : Module.Basis ι k (F.toFunctor.obj X))
    (φ : Module.Dual k (F.toFunctor.obj X)) (x : F.toFunctor.obj X) :
    F.coendComul (mk F X φ x) = ∑ i, mk F X φ (b i) ⊗ₜ[k] mk F X (b.coord i) x := by
  classical
  let := F.finite X
  have e : F.coendComul (mk F X φ x) =
      (toModule k C (F.Coend ⊗[k] F.Coend) fun X =>
        letI := F.finite X
        TensorProduct.map (F.coendRel.mkQ ∘ₗ lof k C F.CoendSummand X)
          (F.coendRel.mkQ ∘ₗ lof k C F.CoendSummand X) ∘ₗ
        TensorProduct.lift ((((TensorProduct.mapBilinear (RingHom.id k) (F.toFunctor.obj X)
          (Module.Dual k (F.toFunctor.obj X)) (F.CoendSummand X) (F.CoendSummand X)).compl₁₂
          (TensorProduct.mk k (Module.Dual k (F.toFunctor.obj X)) (F.toFunctor.obj X))
          (TensorProduct.mk k (Module.Dual k (F.toFunctor.obj X)) (F.toFunctor.obj X)).flip)).compr₂
          (LinearMap.applyₗ (coevaluation k (F.toFunctor.obj X) 1))))
        (lof k C F.CoendSummand X (φ ⊗ₜ[k] x)) := rfl
  rw [e, toModule_lof]
  change TensorProduct.map (F.coendRel.mkQ ∘ₗ lof k C F.CoendSummand X)
    (F.coendRel.mkQ ∘ₗ lof k C F.CoendSummand X) (TensorProduct.map (TensorProduct.mk k _ _ φ)
      ((TensorProduct.mk k _ _).flip x) (coevaluation k (F.toFunctor.obj X) 1)) = _
  rw [coevaluation_eq_sum b, map_sum, map_sum]
  rfl

/-- Each value of `F` has a finite basis of homogeneous vectors. -/
theorem exists_basis (X : C) : ∃ (ι : Type w) (_ : Fintype ι)
    (b : Module.Basis ι k (F.toFunctor.obj X)) (d : ι → ZMod 2),
    (∀ i, b i ∈ F.grading X (d i)) ∧ ∀ i, b.coord i ∈ dualGrading F X (d i) := by
  let := F.finite X
  have h := Decomposition.isInternal (F.grading X)
  let v (i : ZMod 2) := Module.Basis.ofVectorSpace k (F.grading X i)
  refine ⟨_, inferInstance, h.collectedBasis v, Sigma.fst, fun a => h.collectedBasis_mem v a,
    fun a => (Submodule.mem_dualAnnihilator _).2 fun x hx => ?_⟩
  exact h.collectedBasis_repr_of_mem_ne v ((by decide : ∀ i : ZMod 2, i + 1 ≠ i) a.1) hx

/-- The products of two bases form a basis. -/
def mulBasis {X Y : C} {ι κ : Type*} (b : Module.Basis ι k (F.toFunctor.obj X))
    (c : Module.Basis κ k (F.toFunctor.obj Y)) :
    Module.Basis (ι × κ) k (F.toFunctor.obj (X ⊗ Y)) :=
  (b.tensorProduct c).map (Functor.Monoidal.μIso F.toFunctor X Y).toLinearEquiv

/-- The vectors of the product of two bases. -/
theorem mulBasis_apply {X Y : C} {ι κ : Type*} (b : Module.Basis ι k (F.toFunctor.obj X))
    (c : Module.Basis κ k (F.toFunctor.obj Y)) (i : ι × κ) :
    mulBasis F b c i = mulVec F X Y (b i.1) (c i.2) := by
  rw [mulBasis, Module.Basis.map_apply, Module.Basis.tensorProduct_apply']
  rfl

/-- The coordinates of the product of two bases. -/
theorem mulBasis_coord {X Y : C} {ι κ : Type*} (b : Module.Basis ι k (F.toFunctor.obj X))
    (c : Module.Basis κ k (F.toFunctor.obj Y)) (i : ι × κ) :
    (mulBasis F b c).coord i = mulDual F X Y (b.coord i.1) (c.coord i.2) := by
  classical
  refine (mulBasis F b c).ext fun j => ?_
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, mulBasis_apply, mulDual_mulVec,
    Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Prod.ext_iff, ite_mul, one_mul, zero_mul, ite_and]

/-- The algebra `H`: its ring structure. -/
abbrev coendRing : Ring F.Coend :=
  { (inferInstance : AddCommGroup F.Coend) with
    mul a b := F.coendMul a b
    one := F.coendOne
    left_distrib a b c := map_add _ b c
    right_distrib a b c := LinearMap.map_add₂ _ a b c
    zero_mul := LinearMap.map_zero₂ _
    mul_zero _ := map_zero _
    mul_assoc := coendMul_assoc F
    one_mul := coendOne_mul F
    mul_one := mul_coendOne F }

attribute [local instance] coendRing

/-- The algebra `H` over `k`. -/
abbrev coendAlgebra : Algebra k F.Coend :=
  .ofModule (fun r a b => LinearMap.map_smul₂ _ r a b) fun r _ b => map_smul _ r b

attribute [local instance] coendAlgebra

/-- The coalgebra `H`. -/
abbrev coendCoalgebra : Coalgebra k F.Coend where
  comul := F.coendComul
  counit := F.coendCounit
  coassoc := coend_ext F fun X i i' φ _ x _ => by
    obtain ⟨ι, _, b, d, -, -⟩ := exists_basis F X
    simp only [LinearMap.comp_apply, coendComul_mk F b, map_sum, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
    exact Finset.sum_comm
  rTensor_counit_comp_comul := coend_ext F fun X i i' φ _ x _ => by
    obtain ⟨ι, _, b, d, -, -⟩ := exists_basis F X
    simp only [LinearMap.comp_apply, coendComul_mk F b, map_sum, LinearMap.rTensor_tmul,
      coendCounit_mk]
    have h := congrArg (fun ψ => (1 : k) ⊗ₜ[k] mk F X ψ x) (b.sum_dual_apply_smul_coord φ)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.tmul_sum,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h
    exact h
  lTensor_counit_comp_comul := coend_ext F fun X i i' φ _ x _ => by
    obtain ⟨ι, _, b, d, -, -⟩ := exists_basis F X
    simp only [LinearMap.comp_apply, coendComul_mk F b, map_sum, LinearMap.lTensor_tmul,
      coendCounit_mk]
    have h := congrArg (fun y => mk F X φ y ⊗ₜ[k] (1 : k)) (b.sum_repr x)
    simp only [map_sum, map_smul, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul',
      ← TensorProduct.tmul_smul, smul_eq_mul, mul_one] at h
    exact h

attribute [local instance] coendCoalgebra

/-- The parity `z` is an involution of `H`. -/
theorem adParity_adParity (a : F.Coend) : F.adParity (F.adParity a) = a :=
  LinearMap.congr_fun (f := F.adParity ∘ₗ F.adParity) (coend_ext F (g := .id)
    fun X i i' φ hφ x hx => by
      rw [LinearMap.comp_apply, adParity_mk F hφ hx, map_smul, adParity_mk F hφ hx, smul_smul,
        ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, LinearMap.id_apply]) a

/-- The parity `z` is multiplicative on `H`. -/
theorem adParity_coendMul (a b : F.Coend) :
    F.adParity (F.coendMul a b) = F.coendMul (F.adParity a) (F.adParity b) := by
  have key : F.coendMul.compr₂ F.adParity = F.coendMul.compl₁₂ F.adParity F.adParity :=
    coend_ext F fun X i i' φ hφ x hx => coend_ext F fun Y j j' ψ hψ y hy => by
      rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, adParity_mk F hφ hx, adParity_mk F hψ hy,
        map_smul, map_smul, LinearMap.smul_apply, coendMul_mk F hφ hx hψ, map_smul,
        adParity_mk F (mulDual_mem F hφ hψ) (mulVec_mem F hx hy), smul_smul, smul_smul, smul_smul,
        ← pow_add, ← pow_add, ← pow_add]
      congr 1
      exact neg_one_pow_congr ((by decide : ∀ i i' j j' : ZMod 2,
        Even (j.val * (i + i').val + (i + j + (i' + j')).val) ↔
          Even ((j + j').val + (i + i').val + j.val * (i + i').val)) i i' j j')
  exact LinearMap.congr_fun₂ key a b

/-- The component of degree `i` of an element `a` of `H`, half of `a ± z a`. -/
def coendPart (i : ZMod 2) : F.Coend →ₗ[k] F.Coend :=
  (2⁻¹ : k) • (LinearMap.id + (-1 : k) ^ i.val • F.adParity)

/-- The component of degree `i` has degree `i`. -/
theorem coendPart_mem (i : ZMod 2) (a : F.Coend) : coendPart F i a ∈ F.coendGrading i := by
  rw [SuperFiberFunctor.coendGrading, Module.End.mem_eigenspace_iff, coendPart]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add,
    adParity_adParity]
  rcases zmod_two_cases i with rfl | rfl <;>
    simp only [ZMod.val_zero, show (1 : ZMod 2).val = 1 from rfl] <;> module

/-- The components of a homogeneous element of `H`. -/
theorem coendPart_of_mem (h2 : (2 : k) ≠ 0) {i : ZMod 2} {a : F.Coend} (ha : a ∈ F.coendGrading i)
    (j : ZMod 2) : coendPart F j a = if j = i then a else 0 := by
  rw [SuperFiberFunctor.coendGrading, Module.End.mem_eigenspace_iff] at ha
  rw [coendPart, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, ha]
  refine smul_right_injective _ h2 ?_
  simp only [smul_smul, mul_inv_cancel₀ h2, LinearMap.id_apply]
  rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl <;>
    simp only [ZMod.val_zero, show (1 : ZMod 2).val = 1 from rfl, if_true, one_ne_zero,
      zero_ne_one, if_false] <;> module

/-- An element of `H` is the sum of its components. -/
theorem coendPart_add (h2 : (2 : k) ≠ 0) (a : F.Coend) : coendPart F 0 a + coendPart F 1 a = a := by
  refine smul_right_injective _ h2 ?_
  simp only [coendPart, LinearMap.smul_apply, LinearMap.add_apply, smul_add, smul_smul,
    mul_inv_cancel₀ h2, LinearMap.id_apply, ZMod.val_zero, show (1 : ZMod 2).val = 1 from rfl]
  module

/-- The coend `H` is graded by the parity `z`, if the characteristic is not two. -/
abbrev coendGradedAlgebra (h2 : (2 : k) ≠ 0) : GradedAlgebra F.coendGrading :=
  let _ : Decomposition F.coendGrading :=
    .ofLinearMap F.coendGrading
      (lof k (ZMod 2) (fun i => F.coendGrading i) 0 ∘ₗ
          (coendPart F 0).codRestrict _ (coendPart_mem F 0) +
        lof k (ZMod 2) (fun i => F.coendGrading i) 1 ∘ₗ
          (coendPart F 1).codRestrict _ (coendPart_mem F 1))
      (LinearMap.ext fun a => by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, coeLinearMap_lof]
        exact coendPart_add F h2 a)
      (DirectSum.linearMap_ext _ fun i => LinearMap.ext fun a => by
        have h (j : ZMod 2) := coendPart_of_mem F h2 a.2 j
        simp only [LinearMap.comp_apply, LinearMap.add_apply, coeLinearMap_lof, LinearMap.id_apply]
        rcases zmod_two_cases i with rfl | rfl
        · rw [show (coendPart F 0).codRestrict _ (coendPart_mem F 0) a = a from Subtype.ext (h 0),
            show (coendPart F 1).codRestrict _ (coendPart_mem F 1) a = 0 from Subtype.ext (h 1),
            map_zero, add_zero]
        · rw [show (coendPart F 0).codRestrict _ (coendPart_mem F 0) a = 0 from Subtype.ext (h 0),
            show (coendPart F 1).codRestrict _ (coendPart_mem F 1) a = a from Subtype.ext (h 1),
            map_zero, zero_add])
  { one_mem := by
      have h := mk_mem F (unitDual_mem F) (unitVec_mem F)
      rwa [add_zero] at h
    mul_mem i j a b ha hb := by
      rw [SuperFiberFunctor.coendGrading, Module.End.mem_eigenspace_iff] at ha hb ⊢
      refine (adParity_coendMul F a b).trans ?_
      rw [ha, hb, map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_add]
      exact congrArg (· • F.coendMul a b) (neg_one_pow_congr ((by decide :
        ∀ i j : ZMod 2, Even (j.val + i.val) ↔ Even (i + j).val) i j)) }

/-- A sign with an exponent modulo two. -/
theorem neg_one_uzpow_smul {M : Type*} [AddCommGroup M] [Module k M] (i : ZMod 2) (m : M) :
    ((-1 : ℤˣ) ^ i) • m = (-1 : k) ^ i.val • m := by
  rcases zmod_two_cases i with rfl | rfl
  · simp
  · rw [uzpow_one, show (1 : ZMod 2).val = 1 from rfl]
    simp [Units.smul_def]

/-- The comultiplication of `H` sends `1` to `1 ⊗ 1`. -/
theorem coendComul_coendOne : F.coendComul F.coendOne = F.coendOne ⊗ₜ F.coendOne := by
  let e : k ≃ₗ[k] F.toFunctor.obj (𝟙_ C) := (Functor.Monoidal.εIso F.toFunctor).toLinearEquiv
  rw [coendOne_eq, coendComul_mk F ((Module.Basis.singleton Unit k).map e), Fintype.sum_unique]
  have h₁ : (Module.Basis.singleton Unit k).map e default = unitVec F := by
    rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
    rfl
  have h₂ : ((Module.Basis.singleton Unit k).map e).coord default = unitDual F :=
    LinearMap.ext fun x => Module.Basis.singleton_repr ..
  rw [h₁, h₂]

section

variable (h2 : (2 : k) ≠ 0)

/-- The product in the graded tensor square of `H`. -/
theorem of_tmul_mul_of_tmul {s t : ZMod 2} (a₁ : F.Coend) {b₁ : F.Coend}
    (hb : b₁ ∈ F.coendGrading s) {a₂ : F.Coend} (ha : a₂ ∈ F.coendGrading t) (b₂ : F.Coend) :
    letI := coendGradedAlgebra F h2
    GradedTensorProduct.of k F.coendGrading F.coendGrading (a₁ ⊗ₜ b₁) *
        GradedTensorProduct.of k F.coendGrading F.coendGrading (a₂ ⊗ₜ b₂) =
      (-1 : k) ^ (s * t).val • GradedTensorProduct.of k F.coendGrading F.coendGrading
        (F.coendMul a₁ a₂ ⊗ₜ F.coendMul b₁ b₂) := by
  let := coendGradedAlgebra F h2
  rw [← neg_one_uzpow_smul (k := k)]
  exact GradedTensorProduct.tmul_coe_mul_coe_tmul F.coendGrading F.coendGrading a₁ ⟨b₁, hb⟩
    ⟨a₂, ha⟩ b₂

/-- The comultiplication of `H` is multiplicative, with the Koszul sign on the tensor square. -/
theorem coendComul_coendMul (a b : F.Coend) :
    letI := coendGradedAlgebra F h2
    GradedTensorProduct.of k F.coendGrading F.coendGrading (F.coendComul (F.coendMul a b)) =
      GradedTensorProduct.of k F.coendGrading F.coendGrading (F.coendComul a) *
        GradedTensorProduct.of k F.coendGrading F.coendGrading (F.coendComul b) := by
  let := coendGradedAlgebra F h2
  let T : F.Coend →ₗ[k] _ :=
    (GradedTensorProduct.of k F.coendGrading F.coendGrading).toLinearMap ∘ₗ F.coendComul
  have key : F.coendMul.compr₂ T = (LinearMap.mul k _).compl₁₂ T T :=
    coend_ext F fun X i i' φ hφ x hx => coend_ext F fun Y j j' ψ hψ y hy => by
      obtain ⟨ι, _, b, d, hb, hb'⟩ := exists_basis F X
      obtain ⟨κ, _, c, e, hc, hc'⟩ := exists_basis F Y
      rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, coendMul_mk F hφ hx hψ]
      simp only [T, map_smul, LinearMap.comp_apply, coendComul_mk F b, coendComul_mk F c,
        coendComul_mk F (mulBasis F b c), LinearEquiv.coe_coe, LinearMap.mul_apply']
      rw [map_sum, map_sum, map_sum, Finset.sum_mul_sum, ← Finset.sum_product', Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [of_tmul_mul_of_tmul F h2 _ (mk_mem F (hb' p.1) hx) (mk_mem F hψ (hc p.2)),
        coendMul_mk F hφ (hb p.1) hψ, coendMul_mk F (hb' p.1) hx (hc' p.2), mulBasis_apply,
        mulBasis_coord, TensorProduct.smul_tmul_smul, map_smul, smul_smul, ← pow_add, ← pow_add]
      congr 1
      exact neg_one_pow_congr ((by decide : ∀ i i' j d e : ZMod 2, Even (j.val * (i + i').val) ↔
        Even (((d + i') * (j + e)).val + (j.val * (i + d).val + e.val * (d + i').val)))
          i i' j (d p.1) (e p.2))
  exact LinearMap.congr_fun₂ key a b

end

/-- The comultiplication of `H` preserves the degree. -/
theorem coendComul_mem (h2 : (2 : k) ≠ 0) {i : ZMod 2} {a : F.Coend} (ha : a ∈ F.coendGrading i) :
    F.coendComul a ∈ ⨆ j : ZMod 2, LinearMap.range
      (TensorProduct.map (F.coendGrading j).subtype (F.coendGrading (i - j)).subtype) := by
  let W : Submodule k (F.Coend ⊗[k] F.Coend) := ⨆ j : ZMod 2, LinearMap.range
    (TensorProduct.map (F.coendGrading j).subtype (F.coendGrading (i - j)).subtype)
  have key : W.mkQ ∘ₗ F.coendComul ∘ₗ coendPart F i = 0 :=
    coend_ext F fun X l l' φ hφ x hx => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, coendPart_of_mem F h2 (mk_mem F hφ hx),
        LinearMap.zero_apply]
      split_ifs with hi
      · obtain ⟨ι, _, b, d, hb, hb'⟩ := exists_basis F X
        refine (Submodule.Quotient.mk_eq_zero W).2 ?_
        rw [coendComul_mk F b]
        refine Submodule.sum_mem _ fun p _ => Submodule.mem_iSup_of_mem (l + d p)
          ⟨⟨_, mk_mem F hφ (hb p)⟩ ⊗ₜ ⟨mk F X (b.coord p) x, ?_⟩, rfl⟩
        rw [hi, (by decide : ∀ l l' d : ZMod 2, l + l' - (l + d) = d + l') l l' (d p)]
        exact mk_mem F (hb' p) hx
      · rw [map_zero, map_zero]
  have h := LinearMap.congr_fun key a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coendPart_of_mem F h2 ha, if_pos rfl] at h
  exact (Submodule.Quotient.mk_eq_zero W).1 h

/-- A functional on `H` vanishes on the odd elements if it vanishes on the odd generators. -/
theorem apply_of_mem_one (h2 : (2 : k) ≠ 0) {f : F.Coend →ₗ[k] k}
    (hf : ∀ (X : C) (i i' : ZMod 2), ∀ φ ∈ dualGrading F X i, ∀ x ∈ F.grading X i', i ≠ i' →
      f (mk F X φ x) = 0) {a : F.Coend} (ha : a ∈ F.coendGrading 1) : f a = 0 := by
  have key : f ∘ₗ coendPart F 1 = 0 := coend_ext F fun X i i' φ hφ x hx => by
    rw [LinearMap.comp_apply, coendPart_of_mem F h2 (mk_mem F hφ hx), LinearMap.zero_apply]
    split_ifs with hi
    · refine hf X i i' φ hφ x hx ?_
      rintro rfl
      exact (by decide : ∀ l : ZMod 2, 1 ≠ l + l) i hi
    · rw [map_zero]
  have h := LinearMap.congr_fun key a
  rwa [LinearMap.comp_apply, coendPart_of_mem F h2 ha, if_pos rfl] at h

/-- The counit of `H` vanishes on odd elements. -/
theorem coendCounit_of_mem_one (h2 : (2 : k) ≠ 0) {a : F.Coend} (ha : a ∈ F.coendGrading 1) :
    F.coendCounit a = 0 :=
  apply_of_mem_one F h2 (fun X i i' φ hφ x hx h => by rw [coendCounit_mk, dual_apply F hφ hx h]) ha

/-- The parity of a value of `F` is an involution. -/
theorem superParity_superParity {X : C} (x : F.toFunctor.obj X) :
    superParity (F.grading X) (superParity (F.grading X) x) = x :=
  LinearMap.congr_fun (f := superParity (F.grading X) ∘ₗ superParity (F.grading X)) (g := .id)
    (hom_ext F fun i x hx => by
      rw [LinearMap.comp_apply, superParity_of_mem F hx, map_smul, superParity_of_mem F hx,
        smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, LinearMap.id_apply]) x

/-- The character `χ_z` of `H` on a generator. -/
theorem chiZ_mk {X : C} (φ : Module.Dual k (F.toFunctor.obj X)) (x : F.toFunctor.obj X) :
    F.chiZ (mk F X φ x) = φ (superParity (F.grading X) x) := by
  classical
  have e : F.chiZ (mk F X φ x) = toModule k C k (fun X => contractLeft k _ ∘ₗ
    (superParity (F.grading X)).lTensor _) (lof k C F.CoendSummand X (φ ⊗ₜ[k] x)) := rfl
  rw [e, toModule_lof, LinearMap.comp_apply, LinearMap.lTensor_tmul, contractLeft_apply]

/-- The character `χ_z` is multiplicative. -/
theorem chiZ_coendMul (a b : F.Coend) : F.chiZ (F.coendMul a b) = F.chiZ a * F.chiZ b := by
  have key : F.coendMul.compr₂ F.chiZ = (LinearMap.mul k k).compl₁₂ F.chiZ F.chiZ :=
    coend_ext F fun X i i' φ hφ x hx => coend_ext F fun Y j j' ψ hψ y hy => by
      rw [LinearMap.compr₂_apply, coendMul_mk F hφ hx hψ, map_smul, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply', chiZ_mk, chiZ_mk, chiZ_mk, superParity_of_mem F hx,
        superParity_of_mem F hy, superParity_of_mem F (mulVec_mem F hx hy), map_smul, map_smul,
        map_smul, mulDual_mulVec, smul_mul_smul_comm, ← pow_add, smul_smul, ← pow_add]
      rcases eq_or_ne i i' with rfl | hi
      · congr 1
        exact neg_one_pow_congr ((by decide : ∀ i j j' : ZMod 2,
          Even (j.val * (i + i).val + (i + j').val) ↔ Even (i.val + j'.val)) i j j')
      · rw [dual_apply F hφ hx hi, zero_mul, smul_zero, smul_zero]
  exact LinearMap.congr_fun₂ key a b

/-- The character `χ_z` sends `1` to `1`. -/
theorem chiZ_coendOne : F.chiZ F.coendOne = 1 := by
  rw [coendOne_eq, chiZ_mk, superParity_of_mem F (unitVec_mem F), ZMod.val_zero, pow_zero, one_smul,
    unitDual_unitVec]

/-- The parity of the grading of `H` is the adjoint action of `z`. -/
theorem superParity_coendGrading (h2 : (2 : k) ≠ 0) :
    letI := coendGradedAlgebra F h2
    superParity F.coendGrading = F.adParity := by
  let := coendGradedAlgebra F h2
  refine LinearMap.ext fun a => Decomposition.inductionOn F.coendGrading (by simp)
    (fun {i} a => ?_) (fun a b ha hb => by rw [map_add, map_add, ha, hb]) a
  refine Eq.trans ?_ (Module.End.mem_eigenspace_iff.1 a.2).symm
  rw [superParity_apply]
  rcases zmod_two_cases i with rfl | rfl
  · rw [decompose_of_mem_same _ a.2, decompose_of_mem_ne _ a.2 (by decide), sub_zero, ZMod.val_zero,
      pow_zero, one_smul]
  · rw [decompose_of_mem_same _ a.2, decompose_of_mem_ne _ a.2 (by decide), zero_sub,
      show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_smul]

section Rigid

/-- The contraction of the first factor of a product with a functional. -/
def contract (X Y : C) : Module.Dual k (F.toFunctor.obj X) →ₗ[k]
    F.toFunctor.obj (X ⊗ Y) →ₗ[k] F.toFunctor.obj Y :=
  ((TensorProduct.lid k (F.toFunctor.obj Y)).toLinearMap.compRight k ∘ₗ
    LinearMap.rTensorHom (F.toFunctor.obj Y)).compl₂ (Functor.OplaxMonoidal.δ F.toFunctor X Y).hom

/-- The contraction of a product. -/
theorem contract_mulVec {X Y : C} (φ : Module.Dual k (F.toFunctor.obj X)) (x : F.toFunctor.obj X)
    (y : F.toFunctor.obj Y) : contract F X Y φ (mulVec F X Y x y) = φ x • y := by
  have h := congrArg (fun f => f.hom (x ⊗ₜ[k] y)) (Functor.Monoidal.μ_δ F.toFunctor X Y)
  exact congrArg (fun t => TensorProduct.lid k _ (φ.rTensor _ t)) h

/-- A product is the sum over a basis of its contractions. -/
theorem sum_mulVec_contract {X Y : C} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k (F.toFunctor.obj X)) (v : F.toFunctor.obj (X ⊗ Y)) :
    ∑ i, mulVec F X Y (b i) (contract F X Y (b.coord i) v) = v := by
  have h : ∑ i, mulVec F X Y (b i) ∘ₗ contract F X Y (b.coord i) = LinearMap.id :=
    hom_ext₂ F fun _ x _ _ y _ => by
      have h := congrArg (fun x => mulVec F X Y x y) (b.sum_repr x)
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at h
      simpa only [LinearMap.sum_apply, LinearMap.comp_apply, contract_mulVec, map_smul,
        LinearMap.id_apply, Module.Basis.coord_apply] using h
  simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] using
    LinearMap.congr_fun h v

/-- A functional of degree `i` lowers the degree by `i`. -/
theorem proj_contract {X Y : C} {i : ZMod 2} {φ : Module.Dual k (F.toFunctor.obj X)}
    (hφ : φ ∈ dualGrading F X i) (j : ZMod 2) (v : F.toFunctor.obj (X ⊗ Y)) :
    proj F j Y (contract F X Y φ v) = contract F X Y φ (proj F (i + j) (X ⊗ Y) v) :=
  LinearMap.congr_fun (f := proj F j Y ∘ₗ contract F X Y φ)
    (g := contract F X Y φ ∘ₗ proj F (i + j) (X ⊗ Y)) (hom_ext₂ F fun l x hx m y hy => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, contract_mulVec, map_smul]
      rcases eq_or_ne i l with rfl | hi
      · rcases eq_or_ne m j with rfl | hm
        · rw [proj_of_mem F hy, proj_of_mem F (mulVec_mem F hx hy), contract_mulVec]
        · rw [proj_of_mem_ne F hy hm, proj_of_mem_ne F (mulVec_mem F hx hy)
            fun h => hm (add_left_cancel h), map_zero, smul_zero]
      · rw [dual_apply F hφ hx hi, zero_smul]
        rcases eq_or_ne (l + m) (i + j) with hm | hm
        · rw [← hm, proj_of_mem F (mulVec_mem F hx hy), contract_mulVec, dual_apply F hφ hx hi,
            zero_smul]
        · rw [proj_of_mem_ne F (mulVec_mem F hx hy) hm, map_zero]) v

/-- The functor acts on the first factor of a product. -/
theorem map_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) (x : F.toFunctor.obj X)
    (z : F.toFunctor.obj Z) : (F.toFunctor.map (f ▷ Z)).hom (mulVec F X Z x z) =
      mulVec F Y Z ((F.toFunctor.map f).hom x) z :=
  (congrArg (fun h => h.hom (x ⊗ₜ[k] z))
    (Functor.LaxMonoidal.μ_natural_left F.toFunctor f Z)).symm

/-- The functor acts on the second factor of a product. -/
theorem map_whiskerLeft {X Y : C} (f : X ⟶ Y) (Z : C) (x : F.toFunctor.obj X)
    (z : F.toFunctor.obj Z) : (F.toFunctor.map (Z ◁ f)).hom (mulVec F Z X z x) =
      mulVec F Z Y z ((F.toFunctor.map f).hom x) :=
  (congrArg (fun h => h.hom (z ⊗ₜ[k] x))
    (Functor.LaxMonoidal.μ_natural_right F.toFunctor Z f)).symm

/-- The functor preserves degrees. -/
theorem map_mem {X Y : C} (f : X ⟶ Y) {i : ZMod 2} {x : F.toFunctor.obj X}
    (hx : x ∈ F.grading X i) : (F.toFunctor.map f).hom x ∈ F.grading Y i := by
  have h := F.map_decompose f x i
  rw [decompose_of_mem_same _ hx] at h
  exact h ▸ SetLike.coe_mem _

/-- Contraction is natural in the second factor. -/
theorem map_contract {X Y Z : C} (f : X ⟶ Y) (φ : Module.Dual k (F.toFunctor.obj Z))
    (v : F.toFunctor.obj (Z ⊗ X)) : (F.toFunctor.map f).hom (contract F Z X φ v) =
      contract F Z Y φ ((F.toFunctor.map (Z ◁ f)).hom v) :=
  LinearMap.congr_fun (f := (F.toFunctor.map f).hom ∘ₗ contract F Z X φ)
    (g := contract F Z Y φ ∘ₗ (F.toFunctor.map (Z ◁ f)).hom) (hom_ext₂ F fun _ x _ _ y _ => by
      simp only [LinearMap.comp_apply, map_whiskerLeft, contract_mulVec, map_smul]) v

/-- Contraction is natural in the first factor. -/
theorem contract_comp_map {X Y Z : C} (f : X ⟶ Y) (φ : Module.Dual k (F.toFunctor.obj Y))
    (v : F.toFunctor.obj (X ⊗ Z)) : contract F X Z (φ ∘ₗ (F.toFunctor.map f).hom) v =
      contract F Y Z φ ((F.toFunctor.map (f ▷ Z)).hom v) :=
  LinearMap.congr_fun (f := contract F X Z (φ ∘ₗ (F.toFunctor.map f).hom))
    (g := contract F Y Z φ ∘ₗ (F.toFunctor.map (f ▷ Z)).hom) (hom_ext₂ F fun _ x _ _ y _ => by
      simp only [LinearMap.comp_apply, map_whiskerRight, contract_mulVec]) v

variable [RightRigidCategory C]

/-- The functional on the value of `F` at the dual of `X` that a vector defines. -/
def vecHat (X : C) : F.toFunctor.obj X →ₗ[k] Module.Dual k (F.toFunctor.obj (Xᘁ)) :=
  ((mulVec F (Xᘁ) X).compr₂ (unitDual F ∘ₗ (F.toFunctor.map (ε_ X (Xᘁ))).hom)).flip

/-- The vector in the value of `F` at the dual of `X` that a functional defines. -/
def dualHat (X : C) : Module.Dual k (F.toFunctor.obj X) →ₗ[k] F.toFunctor.obj (Xᘁ) :=
  (contract F X (Xᘁ)).flip ((F.toFunctor.map (η_ X (Xᘁ))).hom (unitVec F))

/-- The sum of the products of dual vectors is the image of the coevaluation. -/
theorem sum_mulVec_dualHat {X : C} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k (F.toFunctor.obj X)) :
    ∑ i, mulVec F X (Xᘁ) (b i) (dualHat F X (b.coord i)) =
      (F.toFunctor.map (η_ X (Xᘁ))).hom (unitVec F) :=
  sum_mulVec_contract F b _

/-- The evaluation in terms of the functional of a vector. -/
theorem map_evaluation {X : C} (ξ : F.toFunctor.obj (Xᘁ)) (x : F.toFunctor.obj X) :
    (F.toFunctor.map (ε_ X (Xᘁ))).hom (mulVec F (Xᘁ) X ξ x) = vecHat F X x ξ • unitVec F :=
  (unitDual_smul_unitVec F _).symm

/-- The vector of `φ` evaluates to `φ`. -/
theorem vecHat_dualHat {X : C} (φ : Module.Dual k (F.toFunctor.obj X)) (x : F.toFunctor.obj X) :
    vecHat F X x (dualHat F X φ) = φ x := by
  let := F.finite X
  let b := Module.finBasis k (F.toFunctor.obj X)
  have h := congrArg (fun f => (F.toFunctor.map (ρ_ X).hom).hom
    ((F.toFunctor.map f).hom (mulVec F _ X (unitVec F) x)))
    (ExactPairing.evaluation_coevaluation X (Xᘁ))
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, map_leftUnitor,
    map_whiskerRight] at h
  rw [← sum_mulVec_dualHat F b] at h
  have h' : (F.toFunctor.map (ρ_ X).hom).hom ((F.toFunctor.map (ρ_ X).inv).hom x) = x :=
    congrArg (fun f => f.hom x) (F.toFunctor.mapIso (ρ_ X)).inv_hom_id
  simp only [map_sum, LinearMap.sum_apply, map_associator, map_whiskerLeft, map_evaluation,
    map_smul, map_rightUnitor, h'] at h
  have h₁ := congrArg φ h
  have h₂ := congrArg (fun ψ => vecHat F X x (dualHat F X ψ)) (b.sum_dual_apply_smul_coord φ)
  simp only [map_sum, map_smul, smul_eq_mul] at h₁ h₂
  rw [← h₁, ← h₂]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The functional of a vector of degree `i` has degree `i`. -/
theorem vecHat_mem {X : C} {i : ZMod 2} {x : F.toFunctor.obj X} (hx : x ∈ F.grading X i) :
    vecHat F X x ∈ dualGrading F (Xᘁ) i :=
  (Submodule.mem_dualAnnihilator _).2 fun ξ hξ => by
    have h := map_mem F (ε_ X (Xᘁ)) (mulVec_mem F hξ hx)
    rw [(by decide : ∀ i : ZMod 2, i + 1 + i = 1) i] at h
    exact dual_apply F (unitDual_mem F) h (by decide)

/-- The vector of a functional of degree `i` has degree `i`. -/
theorem dualHat_mem {X : C} {i : ZMod 2} {φ : Module.Dual k (F.toFunctor.obj X)}
    (hφ : φ ∈ dualGrading F X i) : dualHat F X φ ∈ F.grading (Xᘁ) i := by
  have h₀ := map_mem F (η_ X (Xᘁ)) (unitVec_mem F)
  have h₁ : proj F (i + 1) (Xᘁ) (dualHat F X φ) = 0 := by
    refine (proj_contract F hφ (i + 1) _).trans ?_
    rw [(by decide : ∀ i : ZMod 2, i + (i + 1) = 1) i, proj_of_mem_ne F h₀ (by decide), map_zero]
  have h₂ := LinearMap.congr_fun (proj_zero_add_proj_one F (Xᘁ)) (dualHat F X φ)
  rw [LinearMap.add_apply, LinearMap.id_apply] at h₂
  rcases zmod_two_cases i with rfl | rfl
  · rw [show proj F 1 (Xᘁ) (dualHat F X φ) = 0 from h₁, add_zero] at h₂
    exact h₂ ▸ SetLike.coe_mem _
  · rw [show proj F 0 (Xᘁ) (dualHat F X φ) = 0 from h₁, zero_add] at h₂
    exact h₂ ▸ SetLike.coe_mem _

/-- The functional of a vector is natural. -/
theorem vecHat_comp_mate {X Y : C} (f : X ⟶ Y) (x : F.toFunctor.obj X) :
    vecHat F X x ∘ₗ (F.toFunctor.map (fᘁ)).hom = vecHat F Y ((F.toFunctor.map f).hom x) :=
  LinearMap.ext fun ξ => by
    have h := congrArg (fun f => unitDual F ((F.toFunctor.map f).hom (mulVec F (Yᘁ) X ξ x)))
      (rightAdjointMate_comp_evaluation f)
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, map_whiskerRight,
      map_whiskerLeft] at h
    exact h

/-- The vector of a functional is natural. -/
theorem map_mate_dualHat {X Y : C} (f : X ⟶ Y) (φ : Module.Dual k (F.toFunctor.obj Y)) :
    (F.toFunctor.map (fᘁ)).hom (dualHat F Y φ) = dualHat F X (φ ∘ₗ (F.toFunctor.map f).hom) := by
  have h := congrArg (fun f => contract F Y (Xᘁ) φ ((F.toFunctor.map f).hom (unitVec F)))
    (coevaluation_comp_rightAdjointMate f)
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact (map_contract F _ φ _).trans (h.trans (contract_comp_map F f φ _).symm)

/-- The antipode of `H` on the generators of one object. -/
def antipodeAux (X : C) : Module.Dual k (F.toFunctor.obj X) →ₗ[k] F.toFunctor.obj X →ₗ[k] F.Coend :=
  ((mk F (Xᘁ)).compl₁₂ (vecHat F X ∘ₗ proj F 0 X) (dualHat F X)).flip -
    ((mk F (Xᘁ)).compl₁₂ (vecHat F X ∘ₗ proj F 1 X)
      (dualHat F X ∘ₗ (superParity (F.grading X)).dualMap)).flip

/-- The two terms of the antipode. -/
theorem antipodeAux_apply {X : C} (φ : Module.Dual k (F.toFunctor.obj X)) (x : F.toFunctor.obj X) :
    antipodeAux F X φ x = mk F (Xᘁ) (vecHat F X (proj F 0 X x)) (dualHat F X φ) -
      mk F (Xᘁ) (vecHat F X (proj F 1 X x)) (dualHat F X (φ ∘ₗ superParity (F.grading X))) := rfl

omit [RightRigidCategory C] in
/-- The components of a vector are natural. -/
theorem map_proj {X Y : C} (f : X ⟶ Y) (i : ZMod 2) (x : F.toFunctor.obj X) :
    (F.toFunctor.map f).hom (proj F i X x) = proj F i Y ((F.toFunctor.map f).hom x) :=
  (F.map_decompose f x i).symm

open Classical in
/-- The antipode of `H`. -/
def coendAntipode : F.Coend →ₗ[k] F.Coend :=
  F.coendRel.liftQ (toModule k C _ fun X => TensorProduct.lift (antipodeAux F X)) <|
    Submodule.span_le.2 <| by
      rintro _ ⟨X, Y, f, φ, x, rfl⟩
      have h : (φ ∘ₗ (F.toFunctor.map f).hom) ∘ₗ superParity (F.grading X) =
          (φ ∘ₗ superParity (F.grading Y)) ∘ₗ (F.toFunctor.map f).hom :=
        LinearMap.ext fun x => congrArg φ ((map_sub _ _ _).trans
          (congrArg₂ (· - ·) (map_proj F f 0 x) (map_proj F f 1 x)))
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, toModule_lof, lift.tmul]
      rw [antipodeAux_apply, antipodeAux_apply, h, ← map_mate_dualHat, ← map_mate_dualHat, mk_map,
        mk_map, vecHat_comp_mate, vecHat_comp_mate, map_proj, map_proj, sub_self]

/-- The antipode of `H` on a homogeneous generator. -/
theorem coendAntipode_mk {X : C} {i i' : ZMod 2} {φ : Module.Dual k (F.toFunctor.obj X)}
    (hφ : φ ∈ dualGrading F X i) {x : F.toFunctor.obj X} (hx : x ∈ F.grading X i') :
    coendAntipode F (mk F X φ x) = (-1 : k) ^ (i'.val * (i + i').val) •
      mk F (Xᘁ) (vecHat F X x) (dualHat F X φ) := by
  classical
  have e : coendAntipode F (mk F X φ x) = toModule k C F.Coend
      (fun X => TensorProduct.lift (antipodeAux F X)) (lof k C F.CoendSummand X (φ ⊗ₜ[k] x)) := rfl
  rw [e, toModule_lof, lift.tmul, antipodeAux_apply, comp_superParity F hφ]
  rcases zmod_two_cases i' with rfl | rfl
  · rw [proj_of_mem F hx, proj_of_mem_ne F hx (by decide)]
    simp
  · rw [proj_of_mem F hx, proj_of_mem_ne F hx (by decide)]
    simp only [map_zero, LinearMap.zero_apply, zero_sub, map_smul]
    rw [← neg_smul, ← neg_one_mul, ← pow_succ']
    congr 1
    exact neg_one_pow_congr ((by decide : ∀ i : ZMod 2,
      Even (i.val + 1) ↔ Even ((1 : ZMod 2).val * (i + 1).val)) i)

/-- The evaluation is the sum of the products of dual functionals. -/
theorem sum_mulDual_vecHat {X : C} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k (F.toFunctor.obj X)) :
    ∑ i, mulDual F (Xᘁ) X (vecHat F X (b i)) (b.coord i) =
      unitDual F ∘ₗ (F.toFunctor.map (ε_ X (Xᘁ))).hom :=
  hom_ext₂ F fun _ ξ _ _ x _ => by
    have h := congrArg (fun x => vecHat F X x ξ) (b.sum_repr x)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
    simp only [LinearMap.sum_apply, mulDual_mulVec, Module.Basis.coord_apply,
      mul_comm (vecHat _ _ _ _), h]
    rfl

/-- The product of a functional and that of a vector, on the coevaluation. -/
theorem mulDual_vecHat {X : C} (φ : Module.Dual k (F.toFunctor.obj X)) (x : F.toFunctor.obj X) :
    mulDual F X (Xᘁ) φ (vecHat F X x) ∘ₗ (F.toFunctor.map (η_ X (Xᘁ))).hom =
      φ x • unitDual F := LinearMap.ext fun c => by
  let := F.finite X
  let b := Module.finBasis k (F.toFunctor.obj X)
  have h := congrArg φ (b.sum_repr x)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  rw [← unitDual_smul_unitVec F c, map_smul, map_smul, LinearMap.comp_apply,
    ← sum_mulVec_dualHat F b, map_sum, LinearMap.smul_apply, unitDual_unitVec, ← h]
  simp only [mulDual_mulVec, vecHat_dualHat, Module.Basis.coord_apply, mul_comm (φ _), smul_eq_mul,
    mul_one]

/-- The antipode of `H` is a left inverse of the identity. -/
theorem mul_antipode_rTensor (a : F.Coend) :
    LinearMap.mul' k F.Coend ((coendAntipode F).rTensor F.Coend (F.coendComul a)) =
      F.coendCounit a • F.coendOne := by
  have key : LinearMap.mul' k F.Coend ∘ₗ (coendAntipode F).rTensor F.Coend ∘ₗ F.coendComul =
      F.coendCounit.smulRight F.coendOne := coend_ext F fun X i i' φ hφ x hx => by
    obtain ⟨ι, _, b, d, hb, hb'⟩ := exists_basis F X
    have h (p : ι) : F.coendMul (coendAntipode F (mk F X φ (b p))) (mk F X (b.coord p) x) =
        mk F (Xᘁ ⊗ X) (mulDual F (Xᘁ) X (vecHat F X (b p)) (b.coord p))
          (mulVec F (Xᘁ) X (dualHat F X φ) x) := by
      rw [coendAntipode_mk F hφ (hb p), map_smul, LinearMap.smul_apply,
        coendMul_mk F (vecHat_mem F (hb p)) (dualHat_mem F hφ) (hb' p), smul_smul, ← pow_add,
        add_comm i, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    have h' : LinearMap.mul' k F.Coend ((coendAntipode F).rTensor F.Coend
        (F.coendComul (mk F X φ x))) =
          ∑ p, F.coendMul (coendAntipode F (mk F X φ (b p))) (mk F X (b.coord p) x) := by
      rw [coendComul_mk F b, map_sum, map_sum]
      rfl
    refine h'.trans ?_
    rw [Finset.sum_congr rfl fun p _ => h p, ← LinearMap.sum_apply, ← map_sum,
      sum_mulDual_vecHat, ← mk_map, map_evaluation, vecHat_dualHat, map_smul,
      LinearMap.smulRight_apply, coendCounit_mk, coendOne_eq]
  exact LinearMap.congr_fun key a

/-- The antipode of `H` is a right inverse of the identity. -/
theorem mul_antipode_lTensor (a : F.Coend) :
    LinearMap.mul' k F.Coend ((coendAntipode F).lTensor F.Coend (F.coendComul a)) =
      F.coendCounit a • F.coendOne := by
  have key : LinearMap.mul' k F.Coend ∘ₗ (coendAntipode F).lTensor F.Coend ∘ₗ F.coendComul =
      F.coendCounit.smulRight F.coendOne := coend_ext F fun X i i' φ hφ x hx => by
    obtain ⟨ι, _, b, d, hb, hb'⟩ := exists_basis F X
    have h (p : ι) : F.coendMul (mk F X φ (b p)) (coendAntipode F (mk F X (b.coord p) x)) =
        (-1 : k) ^ (i'.val * (i + i').val) • mk F (X ⊗ Xᘁ) (mulDual F X (Xᘁ) φ (vecHat F X x))
          (mulVec F X (Xᘁ) (b p) (dualHat F X (b.coord p))) := by
      rw [coendAntipode_mk F (hb' p) hx, map_smul, coendMul_mk F hφ (hb p) (vecHat_mem F hx),
        smul_smul, ← pow_add]
      congr 1
      exact neg_one_pow_congr ((by decide : ∀ i i' d : ZMod 2,
        Even (i'.val * (d + i').val + i'.val * (i + d).val) ↔ Even (i'.val * (i + i').val))
          i i' (d p))
    have h' : LinearMap.mul' k F.Coend ((coendAntipode F).lTensor F.Coend
        (F.coendComul (mk F X φ x))) =
          ∑ p, F.coendMul (mk F X φ (b p)) (coendAntipode F (mk F X (b.coord p) x)) := by
      rw [coendComul_mk F b, map_sum, map_sum]
      rfl
    refine h'.trans ?_
    rw [Finset.sum_congr rfl fun p _ => h p, ← Finset.smul_sum, ← map_sum, sum_mulVec_dualHat,
      mk_map, mulDual_vecHat, map_smul, LinearMap.smul_apply, LinearMap.smulRight_apply,
      coendCounit_mk, coendOne_eq]
    rcases eq_or_ne i i' with rfl | hi
    · rw [(by decide : ∀ i : ZMod 2, i + i = 0) i, ZMod.val_zero, mul_zero, pow_zero, one_smul]
    · rw [dual_apply F hφ hx hi, zero_smul, smul_zero]
  exact LinearMap.congr_fun key a

/-- The coend of a functor to super vector spaces is a Hopf superalgebra. -/
theorem hopfSuperalgebra (h2 : (2 : k) ≠ 0) :
    letI := coendGradedAlgebra F h2
    HopfSuperalgebra F.coendGrading :=
  let := coendGradedAlgebra F h2
  { supercomm := fun i j a b ha hb => by
      refine (coendMul_comm F h2 ha hb).trans ?_
      rcases Nat.even_or_odd (i.val * j.val) with h | h
      · rw [h.neg_one_pow, h.neg_one_pow, one_smul, one_mul]
        rfl
      · rw [h.neg_one_pow, h.neg_one_pow, neg_one_smul, neg_one_mul]
        rfl
    comul_mem := fun _ _ => coendComul_mem F h2
    comul_one := coendComul_coendOne F
    comul_mul := coendComul_coendMul F h2
    counit_odd := fun _ => coendCounit_of_mem_one F h2
    counit_one := by
      refine (coendCounit_mk F _ _).trans (unitDual_unitVec F)
    counit_mul := coendCounit_coendMul F
    exists_antipode := ⟨coendAntipode F,
      LinearMap.ext fun a =>
        (mul_antipode_rTensor F a).trans (Algebra.algebraMap_eq_smul_one _).symm,
      LinearMap.ext fun a =>
        (mul_antipode_lTensor F a).trans (Algebra.algebraMap_eq_smul_one _).symm⟩ }

/-- The parity `z` is a parity element of the Hopf superalgebra `H`. -/
theorem exists_parityElement (h2 : (2 : k) ≠ 0) :
    letI := coendGradedAlgebra F h2
    ∃ z : (hopfSuperalgebra F h2).ParityElement, z.z.toLinearMap = F.chiZ := by
  let := coendGradedAlgebra F h2
  refine ⟨⟨AlgHom.ofLinearMap F.chiZ (chiZ_coendOne F) (chiZ_coendMul F),
    fun a => apply_of_mem_one F h2 (f := F.chiZ) fun X i i' φ hφ x hx h => ?_,
    coend_ext F fun X i i' φ hφ x hx => ?_, (coend_ext F fun X i i' φ hφ x hx => ?_).trans
      (superParity_coendGrading F h2).symm⟩, rfl⟩
  · rw [chiZ_mk, superParity_of_mem F hx, map_smul, dual_apply F hφ hx h, smul_zero]
  · obtain ⟨ι, _, b, d, hb, hb'⟩ := exists_basis F X
    change LinearMap.mul' k k (TensorProduct.map F.chiZ F.chiZ (F.coendComul (mk F X φ x))) =
      F.coendCounit (mk F X φ x)
    have h := congrArg (φ ∘ₗ superParity (F.grading X)) (b.sum_repr (superParity (F.grading X) x))
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply,
      superParity_superParity] at h
    simp only [coendComul_mk F b, map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, chiZ_mk,
      Module.Basis.coord_apply, coendCounit_mk]
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · obtain ⟨ι, _, b, d, hb, hb'⟩ := exists_basis F X
    change TensorProduct.rid k _ (TensorProduct.map ((TensorProduct.lid k _).toLinearMap ∘ₗ
      TensorProduct.map F.chiZ LinearMap.id) F.chiZ (F.coendComul.rTensor _
        (F.coendComul (mk F X φ x)))) = F.adParity (mk F X φ x)
    simp only [coendComul_mk F b, map_sum, TensorProduct.map_tmul, LinearMap.rTensor_tmul, chiZ_mk,
      Module.Basis.coord_apply, TensorProduct.sum_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, TensorProduct.rid_tmul, LinearMap.id_apply, ← Finset.smul_sum]
    have h := congrArg (mk F X (φ ∘ₗ superParity (F.grading X)))
      (b.sum_repr (superParity (F.grading X) x))
    have h' (y : F.toFunctor.obj X) := congrArg (fun ψ => mk F X ψ y)
      (b.sum_dual_apply_smul_coord (φ ∘ₗ superParity (F.grading X)))
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply] at h h'
    simp only [h', h]
    rw [comp_superParity F hφ, superParity_of_mem F hx, adParity_mk F hφ hx, map_smul, map_smul,
      LinearMap.smul_apply, smul_smul, ← pow_add]
    exact congrArg (· • mk F X φ x) (neg_one_pow_congr
      ((by decide : ∀ i i' : ZMod 2, Even (i'.val + i.val) ↔ Even (i + i').val) i i'))

end Rigid

end AdditionalLemmas.SuperFiberFunctor
