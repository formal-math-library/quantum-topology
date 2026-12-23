/-
The quantum moment map of a torus.
-/
import Canon.ChainFactorization.ModuliAlgebra
import Canon.Lemmas.ChainFactorization.CharacterVariety.TorusModel
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples

/-!
# The quantum moment map of a torus

For a group without roots every vector of degree `x` of an object is the image of the vector `1`
of the line of degree `x`, so naturality determines the matrices of the loops by their values on
the lines, which satisfy `a b = q^(2 B (x, x)) b a` in one handle.  Thus the boundary matrices are
`1`.

## Main results

* `ChainFactorization.TorusMomentMap.momentMatrix_eq_one`: the boundary matrices are `1`.
-/

open CategoryTheory TensorProduct QuantumGroup ChainFactorization.TorusModel

noncomputable section

namespace ChainFactorization.TorusMomentMap

open ModuliGenerators

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

section Apply

variable {V W A : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Ring A]
  [Algebra ℂ A]

variable (A) in
/-- The value of a matrix at a vector. -/
def applyVec (v : V) : (V →ₗ[ℂ] W) ⊗[ℂ] A →ₗ[ℂ] W ⊗[ℂ] A :=
  (LinearMap.applyₗ (R := ℂ) v).rTensor A

/-- If `t` sends `v` to `v ⊗ a`, then `s t` sends it to the value of `s` times `a`. -/
theorem applyVec_mul (s t : Module.End ℂ V ⊗[ℂ] A) (v : V) (a : A)
    (ht : applyVec A v t = v ⊗ₜ a) :
    applyVec A v (s * t) = (LinearMap.mulRight ℂ a).lTensor V (applyVec A v s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul e b =>
    have key : ∀ u : Module.End ℂ V ⊗[ℂ] A, applyVec A v ((e ⊗ₜ b) * u) =
        TensorProduct.map e (LinearMap.mulLeft ℂ b) (applyVec A v u) := fun u => by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul e' b' => simp [applyVec, Module.End.mul_apply]
      | add x y hx hy => simp [mul_add, hx, hy]
    rw [key, ht]
    simp [applyVec]
  | add x y hx hy => simp [add_mul, hx, hy]

theorem applyVec_lcomp (f : V →ₗ[ℂ] W) (v : V) (t : Module.End ℂ W ⊗[ℂ] A) :
    applyVec A v ((LinearMap.lcomp ℂ W f).rTensor A t) = applyVec A (f v) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [applyVec]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem applyVec_llcomp (f : V →ₗ[ℂ] W) (v : V) (t : Module.End ℂ V ⊗[ℂ] A) :
    applyVec A v ((LinearMap.llcomp ℂ V V W f).rTensor A t) =
      f.rTensor A (applyVec A v t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [applyVec]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem applyVec_one (v : V) : applyVec A v (1 : Module.End ℂ V ⊗[ℂ] A) = v ⊗ₜ 1 := by
  simp [applyVec, Algebra.TensorProduct.one_def]

/-- If `s t = 1` and `t` sends `v` to `v ⊗ a`, then `s` sends it to `v ⊗ a'` for a right inverse
`a'` of `a`. -/
theorem applyVec_of_mul_eq_one {s t : Module.End ℂ V ⊗[ℂ] A} (h : s * t = 1) {v : V} {a a' : A}
    (ht : applyVec A v t = v ⊗ₜ a) (ha : a * a' = 1) : applyVec A v s = v ⊗ₜ a' := by
  have h1 := applyVec_mul s t v a ht
  rw [h, applyVec_one] at h1
  have h2 := congrArg ((LinearMap.mulRight ℂ a').lTensor V) h1
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.mulRight_mul, ha,
    LinearMap.mulRight_one, LinearMap.lTensor_id, LinearMap.id_apply, LinearMap.lTensor_tmul,
    LinearMap.mulRight_apply, one_mul] at h2
  exact h2.symm

end Apply

/-- A matrix is determined by its values at the homogeneous vectors. -/
theorem ext_applyVec {A : Type*} [Ring A] [Algebra ℂ A] {V : FreeLusztigRep G ℂ q}
    {s t : Module.End ℂ V.obj.V ⊗[ℂ] A}
    (h : ∀ x, ∀ v ∈ V.obj.weight x, applyVec A v s = applyVec A v t) : s = t := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Free ℂ V.obj.V := V.property.2
  have key : ∀ u : Module.End ℂ V.obj.V ⊗[ℂ] A, ∀ v,
      rTensorHomEquivHomRTensor ℂ V.obj.V V.obj.V A u v = applyVec A v u := fun u v => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [applyVec, rTensorHomEquivHomRTensor_apply]
    | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add]
  refine (rTensorHomEquivHomRTensor ℂ V.obj.V V.obj.V A).injective ?_
  exact V.obj.linearMap_ext fun x v hv => (key s v).trans ((h x v hv).trans (key t v).symm)

variable [IsEmpty I]

variable (G q) in
/-- The one-dimensional object of degree `x`. -/
def line (x : Λ) : FreeLusztigRep G ℂ q :=
  ⟨LusztigRep.ofCharacter G ℂ q (x := x) (fun i => isEmptyElim i) ℂ,
    inferInstanceAs (Module.Finite ℂ ℂ), inferInstanceAs (Module.Free ℂ ℂ)⟩

variable (G q) in
/-- The vector `1` of a line. -/
def vec (x : Λ) : (line G q x).obj.V :=
  (1 : ℂ)

theorem mem_weight_line (x : Λ) (c : (line G q x).obj.V) : c ∈ (line G q x).obj.weight x :=
  (SetLike.ext_iff.1 (singleDegree_self ℂ ℂ x) c).2 trivial

variable (G q) in
/-- The value at `1` of an endomorphism of a line. -/
def lineEntry (x : Λ) : Module.Dual ℂ (Module.End ℂ (line G q x).obj.V) where
  toFun M := M (vec G q x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A matrix on a line is a scalar. -/
theorem eq_one_tmul_entriesOf {A : Type*} [Ring A] [Algebra ℂ A] (x : Λ)
    (t : Module.End ℂ (line G q x).obj.V ⊗[ℂ] A) :
    t = 1 ⊗ₜ entriesOf t (lineEntry G q x) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a =>
    have he : e = lineEntry G q x e • (1 : Module.End ℂ (line G q x).obj.V) :=
      LinearMap.ext_ring (by
        change (e (vec G q x) : ℂ) = lineEntry G q x e * 1
        exact (mul_one (lineEntry G q x e)).symm)
    rw [entriesOf_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← he]
  | add u v hu hv =>
    conv_lhs => rw [hu, hv]
    rw [map_add, LinearMap.add_apply, TensorProduct.tmul_add]

/-- The morphism from the line of degree `x` with value `v` at `1`. -/
def lineHom (V : FreeLusztigRep G ℂ q) {x : Λ} {v : V.obj.V} (hv : v ∈ V.obj.weight x) :
    line G q x ⟶ V :=
  ObjectProperty.homMk ⟨LinearMap.toSpanSingleton ℂ V.obj.V v,
    fun a => by
      refine Hopf.isRepHom_of_adjoin_eq_top
        (RestrictedUq.adjoin_generators G.latticeDatum ℂ q) (fun b hb => ?_) a
      rcases hb with (⟨p, -⟩ | ⟨p, -⟩) | ⟨μ, rfl⟩
      · exact isEmptyElim p.1
      · exact isEmptyElim p.1
      · refine LinearMap.ext fun c => ?_
        refine (congrArg (LinearMap.toSpanSingleton ℂ V.obj.V v)
          ((line G q x).obj.K_apply μ x c (mem_weight_line x c))).trans ?_
        exact (map_smul _ _ _).trans (V.obj.K_apply μ x _ (Submodule.smul_mem _ _ hv)).symm,
    fun y c hc => by
      by_cases hy : y = x
      · subst hy
        exact Submodule.smul_mem _ _ hv
      · show (show ℂ from c) • v ∈ _
        rw [show (show ℂ from c) = 0 from eq_zero_of_mem_singleDegree ℂ ℂ hy hc, zero_smul]
        exact zero_mem _⟩

theorem lineHom_vec (V : FreeLusztigRep G ℂ q) {x : Λ} {v : V.obj.V} (hv : v ∈ V.obj.weight x) :
    (lineHom V hv).hom.1 (vec G q x) = v :=
  one_smul ℂ v

variable (D : RibbonDatum G ℂ q) {g : ℕ}

omit [IsEmpty I] in
/-- The relations hold for matrices in the moduli algebra. -/
theorem mk_entries_eq_zero {E : Type*} [Ring E] [Algebra ℂ E]
    (s t : E ⊗[ℂ] TensorAlgebra ℂ (Space G q g))
    (h : ∀ ξ, Relator D g (entriesOf (s - t) ξ)) :
    Algebra.TensorProduct.map (AlgHom.id ℂ E)
        (moduliAlgebra.mk D g) s =
      Algebra.TensorProduct.map (AlgHom.id ℂ E)
        (moduliAlgebra.mk D g) t := by

  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (ext_entriesOf fun ξ => ?_))
  refine ((entriesOf_map _ (s - t) ξ).trans (PresentedAlgebra.mk_eq_zero _ _ (h ξ))).trans ?_
  simp

/-- The scalar of a loop on the line of degree `x`. -/
def loopScalar (g : ℕ) (l : SurfaceLoop g) (x : Λ) : moduliAlgebra D g :=
  entriesOf (loopMatrix D g l (line G q x)) (lineEntry G q x)

theorem loopMatrix_line (l : SurfaceLoop g) (x : Λ) :
    loopMatrix D g l (line G q x) = 1 ⊗ₜ loopScalar D g l x :=
  eq_one_tmul_entriesOf x _

omit [IsEmpty I] in
theorem loopMatrix_mul_inv (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    loopMatrix D g l V * loopMatrix D g l.inv V = 1 := by
  rw [loopMatrix, loopMatrix, ← map_mul, ← map_one (Algebra.TensorProduct.map
    (AlgHom.id ℂ (Module.End ℂ V.obj.V))
    (moduliAlgebra.mk D g))]
  exact mk_entries_eq_zero D _ _ fun ξ => Relator.mulInv l V ξ

theorem loopScalar_mul_inv (l : SurfaceLoop g) (x : Λ) :
    loopScalar D g l x * loopScalar D g l.inv x = 1 := by
  have h := loopMatrix_mul_inv D l (line G q x)
  rw [loopMatrix_line, loopMatrix_line, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    Algebra.TensorProduct.one_def] at h
  have h2 := congrArg (fun t => entriesOf t (lineEntry G q x)) h
  simp only [entriesOf_tmul] at h2
  rw [show lineEntry G q x 1 = (1 : ℂ) from rfl, one_smul, one_smul] at h2
  exact h2

omit [IsEmpty I] in
theorem entriesOf_lTensor {F A B : Type*} [AddCommGroup F] [Module ℂ F] [AddCommGroup A]
    [Module ℂ A] [AddCommGroup B] [Module ℂ B] (φ : A →ₗ[ℂ] B) (t : F ⊗[ℂ] A)
    (ξ : Module.Dual ℂ F) : entriesOf (φ.lTensor F t) ξ = φ (entriesOf t ξ) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp [entriesOf_tmul]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

omit [IsEmpty I] in
theorem rTensor_map {E F A B : Type*} [Ring E] [Algebra ℂ E] [AddCommGroup F] [Module ℂ F]
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (k : E →ₗ[ℂ] F)
    (t : E ⊗[ℂ] A) :
    k.rTensor B (Algebra.TensorProduct.map (AlgHom.id ℂ E) φ t) =
      φ.toLinearMap.lTensor F (k.rTensor A t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e a => simp
  | add a b ha hb => simp only [map_add, ha, hb]

omit [IsEmpty I] in
/-- The matrices of the generating loops commute with the morphisms. -/
theorem loopMatrix_natural (l : SurfaceLoop g) (hl : l ∈ positiveLoops g)
    {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W) :
    (LinearMap.llcomp ℂ V.obj.V V.obj.V W.obj.V f.hom.1).rTensor _ (loopMatrix D g l V) =
      (LinearMap.lcomp ℂ W.obj.V f.hom.1).rTensor _ (loopMatrix D g l W) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Free ℂ V.obj.V := V.property.2
  have : Module.Finite ℂ W.obj.V := W.property.1
  have : Module.Free ℂ W.obj.V := W.property.2
  simp only [loopMatrix]
  refine ((rTensor_map _ _ _).trans ?_).trans (rTensor_map _ _ _).symm
  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (ext_entriesOf fun ξ => ?_))
  refine ((entriesOf_lTensor _ _ ξ).trans
    (PresentedAlgebra.mk_eq_zero _ _ (Relator.naturality l hl f ξ))).trans ?_
  simp only [map_zero, LinearMap.zero_apply]

theorem applyVec_loopMatrix_of_positive (l : SurfaceLoop g) (hl : l ∈ positiveLoops g)
    (V : FreeLusztigRep G ℂ q) {x : Λ} {v : V.obj.V} (hv : v ∈ V.obj.weight x) :
    applyVec _ v (loopMatrix D g l V) = v ⊗ₜ loopScalar D g l x := by
  have h := congrArg (applyVec (moduliAlgebra D g) (vec G q x))
    (loopMatrix_natural D l hl (lineHom V hv))
  rw [applyVec_llcomp, applyVec_lcomp, lineHom_vec, loopMatrix_line] at h
  refine h.symm.trans ?_
  simp only [applyVec, LinearMap.rTensor_tmul, LinearMap.applyₗ_apply_apply, Module.End.one_apply,
    lineHom_vec]

/-- The matrix of a loop multiplies a vector of degree `x` by the scalar of the loop on the
line. -/
theorem applyVec_loopMatrix (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) {x : Λ} {v : V.obj.V}
    (hv : v ∈ V.obj.weight x) :
    applyVec _ v (loopMatrix D g l V) = v ⊗ₜ loopScalar D g l x := by
  have step : ∀ m ∈ positiveLoops g,
      applyVec _ v (loopMatrix D g m.inv V) = v ⊗ₜ loopScalar D g m.inv x := by
    intro m hm
    exact applyVec_of_mul_eq_one (by simpa using loopMatrix_mul_inv D m.inv V)
      (applyVec_loopMatrix_of_positive D m hm V hv) (loopScalar_mul_inv D m x)
  cases l with
  | a i => exact applyVec_loopMatrix_of_positive D _ ⟨i, Or.inl rfl⟩ V hv
  | b i => exact applyVec_loopMatrix_of_positive D _ ⟨i, Or.inr rfl⟩ V hv
  | aInv i => exact step (.a i) ⟨i, Or.inl rfl⟩
  | bInv i => exact step (.b i) ⟨i, Or.inr rfl⟩

/-- In one handle `a b = q^(-2 B (x, x)) b a` on the line of degree `x`. -/
theorem loopScalar_handle (i : Fin g) (x : Λ) :
    loopScalar D g (.a i) x * loopScalar D g (.b i) x =
      (((D.bicharacter x x * D.bicharacter x x)⁻¹ : ℂˣ) : ℂ) •
        (loopScalar D g (.b i) x * loopScalar D g (.a i) x) := by
  let L := line G q x
  let c : ℂˣ := (D.bicharacter x x)⁻¹
  have hR : rMatrix D L L = (c : ℂ) • (1 : Module.End ℂ (L.obj.V ⊗[ℂ] L.obj.V)) :=
    TensorProduct.ext' fun v w => rMatrix_tmul D L L (mem_weight_line x v) (mem_weight_line x w)
  have hR' : rMatrixOp D L L = (c : ℂ) • (1 : Module.End ℂ (L.obj.V ⊗[ℂ] L.obj.V)) :=
    TensorProduct.ext' fun v w => by
      simp [rMatrixOp, hR]
  have h := mk_entries_eq_zero D _ _ fun ξ => Relator.handle i L L ξ
  simp only [map_mul, const, map_leftFactor, map_rightFactor, Algebra.TensorProduct.map_tmul,
    map_one, AlgHom.id_apply] at h
  simp only [hR', hR] at h
  have hb : Algebra.TensorProduct.map (AlgHom.id ℂ _) (moduliAlgebra.mk D g)
      (ModuliGenerators.matrix (.b i) L) =
      1 ⊗ₜ loopScalar D g (.b i) x := loopMatrix_line D _ x
  have ha : Algebra.TensorProduct.map (AlgHom.id ℂ _) (moduliAlgebra.mk D g)
      (ModuliGenerators.matrix (.a i) L) =
      1 ⊗ₜ loopScalar D g (.a i) x := loopMatrix_line D _ x
  simp only [hb, ha, leftFactor, rightFactor, Algebra.TensorProduct.map_tmul, map_one,
    AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_smul_comm,
    smul_smul] at h
  let ξ : Module.Dual ℂ (Module.End ℂ (L.obj.V ⊗[ℂ] L.obj.V)) :=
    { toFun := fun M => TensorProduct.lid ℂ ℂ (M (vec G q x ⊗ₜ[ℂ] vec G q x))
      map_add' := fun _ _ => map_add (TensorProduct.lid ℂ ℂ) _ _
      map_smul' := fun r _ => map_smul (TensorProduct.lid ℂ ℂ) r _ }
  have h1 : ξ 1 = 1 := (TensorProduct.lid_tmul _ _).trans (one_smul ℂ (1 : ℂ))
  have h2 := congrArg (fun t => entriesOf t ξ) h
  simp only [entriesOf_tmul, map_smul, h1, smul_eq_mul, mul_one] at h2
  have h3 := congrArg (((c⁻¹ : ℂˣ) : ℂ) • ·) h2
  simp only [smul_smul, ← Units.val_mul] at h3
  rw [inv_mul_cancel, Units.val_one, one_smul] at h3
  rw [h3]
  congr 2
  simp [c, mul_inv_rev]

omit [IsEmpty I] in
theorem prod_ofFn_eq_one {A : Type*} [Semiring A] {n : ℕ} (f : Fin n → A) (h : ∀ i, f i = 1) :
    (List.ofFn f).prod = 1 := by
  rw [show f = fun _ => 1 from funext h, List.ofFn_const, List.prod_replicate, one_pow]

/-- The inverse square of the twist multiplies the degree `x` by `q^(2 B (x, x))`. -/
theorem applyVec_twistSqInv {A : Type*} [Ring A] [Algebra ℂ A] (V : FreeLusztigRep G ℂ q) {x : Λ}
    {v : V.obj.V} (hv : v ∈ V.obj.weight x) :
    applyVec A v (twistSqInv D V ⊗ₜ[ℂ] 1) =
      v ⊗ₜ (((D.bicharacter x x * D.bicharacter x x : ℂˣ) : ℂ) • 1) := by
  classical
  rw [twistSqInv_tmul_one, diag, map_sum, Finset.sum_eq_single x]
  · simp [applyVec, V.obj.proj_of_mem hv]
  · intro y _ hy
    simp [applyVec, V.obj.proj_of_mem_of_ne hv (Ne.symm hy)]
  · intro hx
    simp [applyVec, proj_eq_zero V hx, show v = 0 from
      (V.obj.proj_of_mem hv).symm.trans (by rw [proj_eq_zero V hx]; rfl)]

omit [IsEmpty I] in
/-- If `a b = c b a` then `c⁻¹ b a⁻¹ b⁻¹ a = 1`, read at a vector of degree `x`. -/
theorem applyVec_commutator {A : Type*} [Ring A] [Algebra ℂ A] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (v : V) {T B A' B' M : Module.End ℂ V ⊗[ℂ] A} {a b a' b' : A} (c : ℂˣ)
    (hT : applyVec A v T = v ⊗ₜ (((c⁻¹ : ℂˣ) : ℂ) • 1)) (hB : applyVec A v B = v ⊗ₜ b)
    (hA' : applyVec A v A' = v ⊗ₜ a') (hB' : applyVec A v B' = v ⊗ₜ b')
    (hM : applyVec A v M = v ⊗ₜ a) (hbb : b * b' = 1) (hbb' : b' * b = 1) (haa' : a' * a = 1)
    (hab : a * b = (c : ℂ) • (b * a)) :
    applyVec A v (T * B * A' * B' * M) = applyVec A v 1 := by
  rw [applyVec_mul _ _ v a hM, applyVec_mul _ _ v b' hB', applyVec_mul _ _ v a' hA',
    applyVec_mul _ _ v b hB, hT, applyVec_one]
  simp only [LinearMap.lTensor_tmul, LinearMap.mulRight_apply]
  congr 1
  have hba : b' * a = (c : ℂ) • (a * b') := by
    calc b' * a = b' * (a * b) * b' := by rw [mul_assoc, mul_assoc, hbb, mul_one]
      _ = (c : ℂ) • (b' * b * (a * b')) := by
        rw [hab, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, mul_assoc]
      _ = _ := by rw [hbb', one_mul]
  calc ((c⁻¹ : ℂˣ) : ℂ) • (1 : A) * b * a' * b' * a
      = ((c⁻¹ : ℂˣ) : ℂ) • (b * (a' * (b' * a))) := by
        simp only [smul_mul_assoc, one_mul, mul_assoc]
    _ = 1 := by
      rw [hba, mul_smul_comm, mul_smul_comm, smul_smul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_smul, ← mul_assoc a', haa', one_mul, hbb]

/-- For a torus every boundary matrix is `1` in the moduli algebra. -/
theorem momentMatrix_eq_one (V : FreeLusztigRep G ℂ q) : momentMatrix D g V = 1 :=
  prod_ofFn_eq_one _ fun i => ext_applyVec fun x _ hv =>
    applyVec_commutator _ (D.bicharacter x x * D.bicharacter x x)⁻¹
      ((inv_inv (D.bicharacter x x * D.bicharacter x x)).symm ▸ applyVec_twistSqInv D V hv)
      (applyVec_loopMatrix D _ V hv)
      (applyVec_loopMatrix D _ V hv) (applyVec_loopMatrix D _ V hv)
      (applyVec_loopMatrix D _ V hv) (loopScalar_mul_inv D (.b i) x)
      (loopScalar_mul_inv D (.bInv i) x) (loopScalar_mul_inv D (.aInv i) x)
      (loopScalar_handle D i x)

end ChainFactorization.TorusMomentMap

end
