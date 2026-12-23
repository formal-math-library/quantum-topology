/-
The twist of a representation by an affine torsor and its right adjoint.
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorDescent
import Canon.Lemmas.InvariantTheory.Comodule.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# The twist by a torsor and its right adjoint

Let `Spec B → Spec A` be a torsor under the affine group scheme `Spec H` over `k`: a coaction `ρ` of
`H` on the faithfully flat `A`-algebra `B` whose shear map `B ⊗[A] B → B ⊗[k] H` is bijective.  A
representation `V` of the group scheme, a comodule over `H` of any dimension, has the twist
`(B ⊗[k] V)^H`, the `A`-module `RightComodule.equivariantElements`.  An `A`-module `F` has the
representation `B ⊗[A] F`, on which the group scheme acts through `B`.  The first functor is left
adjoint to the second.  The proof is faithfully flat descent.

## Main results

All names are in `ComplementaryLemmas.TorsorTwist`.

* `exact_amitsurMap`: faithfully flat descent of elements.
* `baseComodule`: the representation `B ⊗[A] F`; `exists_of_baseCoact_eq`: its invariants are `F`.
* `homEquiv`: the adjunction; `homEquiv_comp`, `homEquiv_restrict`: it is natural.
-/

noncomputable section

open Coalgebra TensorProduct

namespace ComplementaryLemmas.TorsorTwist

section Descent

variable (A B F : Type*) [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup F] [Module A F]

/-- The difference of the two maps `B ⊗ F → B ⊗ B ⊗ F`. -/
def amitsurMap : B ⊗[A] F →ₗ[A] B ⊗[A] (B ⊗[A] F) :=
  TensorProduct.mk A B (B ⊗[A] F) 1 - (TensorProduct.mk A B F 1).lTensor B

/-- The multiplication of the first two factors of `B ⊗ B ⊗ F`. -/
def contract : B ⊗[A] (B ⊗[A] F) →ₗ[A] B ⊗[A] F :=
  (LinearMap.mul' A B).rTensor F ∘ₗ (TensorProduct.assoc A B B F).symm.toLinearMap

/-- The multiplication on a pure tensor. -/
@[simp]
theorem contract_tmul (b b' : B) (f : F) : contract A B F (b ⊗ₜ (b' ⊗ₜ f)) = (b * b') ⊗ₜ f :=
  rfl

/-- The multiplication contracts the base change of the difference. -/
theorem contract_amitsurMap (y : B ⊗[A] (B ⊗[A] F)) :
    contract A B (B ⊗[A] F) ((amitsurMap A B F).lTensor B y) =
      y - (TensorProduct.mk A B F 1).lTensor B (contract A B F y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul b z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]; abel
    | tmul b' f => simp [amitsurMap]

/-- Faithfully flat descent of elements. -/
theorem exact_amitsurMap [Module.FaithfullyFlat A B] :
    Function.Exact (TensorProduct.mk A B F 1) (amitsurMap A B F) := by
  refine (Module.FaithfullyFlat.lTensor_exact_iff_exact A B _ _).1 fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
  · have key := contract_amitsurMap A B F y
    rw [hy, map_zero, eq_comm, sub_eq_zero] at key
    exact ⟨_, key.symm⟩
  · rintro ⟨z, rfl⟩
    rw [← LinearMap.lTensor_comp_apply]
    have : amitsurMap A B F ∘ₗ TensorProduct.mk A B F 1 = 0 := by
      ext f
      simp [amitsurMap]
    rw [this]
    simp

end Descent

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra A B] [Algebra k B]
  [IsScalarTower k A B]

section Dot

variable {N N' : Type*} [AddCommGroup N] [Module B N] [Module k N] [IsScalarTower k B N]
  [AddCommGroup N'] [Module B N'] [Module k N'] [IsScalarTower k B N']

variable (N) in
/-- The action of `B ⊗ H` on `N ⊗ H` for a `B`-module `N`. -/
def dot : B ⊗[k] H →ₗ[k] N ⊗[k] H →ₗ[k] N ⊗[k] H :=
  TensorProduct.map₂ (Algebra.lsmul k k N).toLinearMap (LinearMap.mul k H)

/-- The action on pure tensors. -/
@[simp]
theorem dot_tmul (b : B) (h : H) (n : N) (h' : H) :
    dot N (b ⊗ₜ[k] h) (n ⊗ₜ[k] h') = (b • n) ⊗ₜ[k] (h * h') :=
  rfl

/-- The action is compatible with products. -/
theorem dot_mul (z w : B ⊗[k] H) (x : N ⊗[k] H) : dot N (z * w) x = dot N z (dot N w x) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, LinearMap.add_apply, ha, hb]
  | tmul b h =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [mul_add, map_add, LinearMap.add_apply, ha, hb]
    | tmul b' h' =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul n l => simp [mul_smul, mul_assoc]

/-- The unit acts as the identity. -/
theorem dot_one (x : N ⊗[k] H) : dot N (1 : B ⊗[k] H) x = x := by
  rw [Algebra.TensorProduct.one_def]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul n l => simp

/-- A `B`-linear map commutes with the action. -/
theorem rTensor_dot (g : N →ₗ[B] N') (z : B ⊗[k] H) (x : N ⊗[k] H) :
    (g.restrictScalars k).rTensor H (dot N z x) = dot N' z ((g.restrictScalars k).rTensor H x) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul b h =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul n l => simp

end Dot

variable {V : Type*} [AddCommGroup V] [Module k V] (δ : RightComodule k H V)
  (ρ : B →ₐ[A] B ⊗[k] H) (F : Type*) [AddCommGroup F] [Module A F]

/-- The coaction on `B ⊗ F` through the first factor. -/
def baseCoact : B ⊗[A] F →ₗ[A] (B ⊗[A] F) ⊗[k] H :=
  (AlgebraTensorModule.rightComm A k A B H F).toLinearMap ∘ₗ ρ.toLinearMap.rTensor F

/-- The coaction on `B ⊗ F` at a pure tensor. -/
theorem baseCoact_tmul (b : B) (f : F) :
    baseCoact ρ F (b ⊗ₜ f) =
      (((TensorProduct.mk A B F).flip f).restrictScalars k).rTensor H (ρ b) := by
  rw [baseCoact, LinearMap.comp_apply, LinearMap.rTensor_tmul]
  change AlgebraTensorModule.rightComm A k A B H F (ρ b ⊗ₜ f) = _
  induction ρ b using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | tmul b h => simp

/-- The coaction on `B ⊗ F` is semilinear. -/
theorem baseCoact_smul (b : B) (x : B ⊗[A] F) :
    baseCoact ρ F (b • x) = dot (B ⊗[A] F) (ρ b) (baseCoact ρ F x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul b' f =>
    rw [TensorProduct.smul_tmul', baseCoact_tmul, baseCoact_tmul, smul_eq_mul, map_mul]
    generalize ρ b = z
    generalize ρ b' = w
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [add_mul, map_add, LinearMap.add_apply, ha, hb]
    | tmul b h =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [mul_add, map_add, ha, hb]
      | tmul b' h' => simp [TensorProduct.smul_tmul']

/-- The diagonal coaction on `B ⊗ V`. -/
def diagonalCoact : B ⊗[k] V →ₗ[k] (B ⊗[k] V) ⊗[k] H :=
  TensorProduct.lift ((dot (B ⊗[k] V)).compl₂
    ((TensorProduct.mk k B V 1).rTensor H ∘ₗ δ.coact) ∘ₗ (ρ.restrictScalars k).toLinearMap)

/-- The diagonal coaction at a pure tensor. -/
theorem diagonalCoact_tmul (b : B) (v : V) :
    diagonalCoact δ ρ (b ⊗ₜ v) =
      dot (B ⊗[k] V) (ρ b) ((TensorProduct.mk k B V 1).rTensor H (δ.coact v)) :=
  rfl

/-- The diagonal coaction is semilinear. -/
theorem diagonalCoact_smul (b : B) (x : B ⊗[k] V) :
    diagonalCoact δ ρ (b • x) = dot (B ⊗[k] V) (ρ b) (diagonalCoact δ ρ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul b' v =>
    rw [TensorProduct.smul_tmul', diagonalCoact_tmul, diagonalCoact_tmul, smul_eq_mul, map_mul,
      dot_mul]

/-- The equivariant elements are those fixed by the diagonal coaction. -/
theorem mem_equivariantElements_iff (x : B ⊗[k] V) :
    x ∈ δ.equivariantElements ρ ↔ diagonalCoact δ ρ x = x ⊗ₜ[k] (1 : H) := by
  have h : TensorProduct.assoc k B V H (diagonalCoact δ ρ x - x ⊗ₜ[k] (1 : H)) =
      δ.torsorDefect ρ x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add (δ.torsorDefect ρ), ← hx, ← hy, ← map_add, map_add (diagonalCoact δ ρ), add_tmul]
      congr 1
      abel
    | tmul b v =>
      rw [map_sub, diagonalCoact_tmul, RightComodule.torsorDefect, LinearMap.sub_apply]
      congr 1
      · simp only [LinearMap.comp_apply, AlgebraTensorModule.map_tmul, LinearEquiv.coe_coe,
          AlgHom.toLinearMap_apply]
        generalize ρ b = z
        generalize δ.coact v = c
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [add_tmul, map_add, LinearMap.add_apply, hp, hq]
        | tmul p h =>
          induction c using TensorProduct.induction_on with
          | zero => simp
          | add c c' hc hc' => simp only [tmul_add, map_add, hc, hc']
          | tmul u l => simp [RightComodule.diagonalProduct, TensorProduct.smul_tmul']
  rw [RightComodule.equivariantElements, LinearMap.mem_ker, ← h, LinearEquiv.map_eq_zero_iff,
    sub_eq_zero]


/-- The `B`-linear extension of an equivariant map to `B ⊗ F` respects the coactions. -/
theorem baseCoact_liftBaseChange {f : V →ₗ[k] B ⊗[A] F}
    (hf : f.rTensor H ∘ₗ δ.coact = (baseCoact ρ F).restrictScalars k ∘ₗ f) (x : B ⊗[k] V) :
    baseCoact ρ F (f.liftBaseChange B x) =
      ((f.liftBaseChange B).restrictScalars k).rTensor H (diagonalCoact δ ρ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b v =>
    rw [LinearMap.liftBaseChange_tmul, baseCoact_smul, diagonalCoact_tmul, rTensor_dot,
      ← LinearMap.rTensor_comp_apply]
    congr 1
    refine (LinearMap.congr_fun hf v).symm.trans ?_
    rw [LinearMap.comp_apply]
    congr 2
    ext v
    simp

variable (hassoc : ∀ b, TensorProduct.assoc k B H H
    ((ρ.restrictScalars k).toLinearMap.rTensor H (ρ b)) =
      (comul (R := k) (A := H)).lTensor B (ρ b))
  (hcounit : ∀ b, TensorProduct.rid k B ((counit (R := k) (A := H)).lTensor B (ρ b)) = b)
  (hsh : Function.Bijective (RightComodule.shearMap ρ))

/-- The right adjoint of the twist: `B ⊗ F` as a representation. -/
def baseComodule : RightComodule k H (B ⊗[A] F) where
  coact := (baseCoact ρ F).restrictScalars k
  coassoc := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.restrictScalars_apply]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b f =>
      let θ : B →ₗ[k] B ⊗[A] F := ((TensorProduct.mk A B F).flip f).restrictScalars k
      have hθ : (baseCoact ρ F).restrictScalars k ∘ₗ θ =
          θ.rTensor H ∘ₗ (ρ.restrictScalars k).toLinearMap :=
        LinearMap.ext fun b ↦ baseCoact_tmul ρ F b f
      have hnat : ∀ z : (B ⊗[k] H) ⊗[k] H, TensorProduct.assoc k (B ⊗[A] F) H H
          ((θ.rTensor H).rTensor H z) = θ.rTensor (H ⊗[k] H) (TensorProduct.assoc k B H H z) :=
        fun z ↦ by
          rw [LinearMap.rTensor_tensor]
          simp
      rw [baseCoact_tmul, ← LinearMap.rTensor_comp_apply, hθ, LinearMap.rTensor_comp_apply, hnat,
        hassoc, ← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        LinearMap.lTensor_comp_rTensor]
  coact_counit := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.restrictScalars_apply]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b f =>
      rw [baseCoact_tmul, RightComodule.rid_lTensor_rTensor, hcounit]
      rfl

variable {F} in
/-- The coactions on `B ⊗ F` are natural in `F`. -/
theorem isEquivariant_lTensor {F' : Type*} [AddCommGroup F'] [Module A F'] (g : F →ₗ[A] F') :
    (baseComodule ρ F hassoc hcounit).IsEquivariant (baseComodule ρ F' hassoc hcounit)
      ((g.lTensor B).restrictScalars k) := by
  refine LinearMap.ext fun x ↦ ?_
  change ((g.lTensor B).restrictScalars k).rTensor H (baseCoact ρ F x) =
    baseCoact ρ F' (g.lTensor B x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b f =>
    rw [LinearMap.lTensor_tmul, baseCoact_tmul, baseCoact_tmul, ← LinearMap.rTensor_comp_apply]
    rfl

include hsh in
/-- The invariants of `B ⊗ F` are `F`. -/
theorem exists_of_baseCoact_eq [Module.FaithfullyFlat A B] {x : B ⊗[A] F}
    (hx : baseCoact ρ F x = x ⊗ₜ[k] (1 : H)) : ∃! y : F, (1 : B) ⊗ₜ[A] y = x := by
  let S : B ⊗[A] (B ⊗[A] F) ≃ₗ[A] (B ⊗[A] F) ⊗[k] H :=
    (TensorProduct.assoc A B B F).symm ≪≫ₗ
      TensorProduct.congr (LinearEquiv.ofBijective
        ((RightComodule.shearMap ρ).restrictScalars A).toLinearMap hsh) (LinearEquiv.refl A F) ≪≫ₗ
          AlgebraTensorModule.rightComm A k A B H F
  have h₁ : ∀ z, S (1 ⊗ₜ z) = baseCoact ρ F z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul b f =>
      have : RightComodule.shearMap ρ (1 ⊗ₜ b) = ρ b := by
        rw [RightComodule.shearMap, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      simp [S, baseCoact, this]
  have h₂ : ∀ z, S ((TensorProduct.mk A B F 1).lTensor B z) = z ⊗ₜ[k] (1 : H) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul b f => simp [S, RightComodule.shearMap, Algebra.TensorProduct.one_def]
  have hd : amitsurMap A B F x = 0 := by
    refine (LinearEquiv.map_eq_zero_iff S).1 ?_
    rw [amitsurMap, LinearMap.sub_apply, map_sub, TensorProduct.mk_apply, h₁, h₂, hx, sub_self]
  obtain ⟨y, hy⟩ := (exact_amitsurMap A B F x).1 hd
  refine ⟨y, hy, fun y' hy' ↦ ?_⟩
  exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) F (hy'.trans hy.symm)

include hassoc hcounit hsh in
/-- An equivariant map from `V` to `B ⊗ F` restricts to a map from the twist of `V` to `F`. -/
theorem existsUnique_ofEquivariant [Module.FaithfullyFlat A B] {f : V →ₗ[k] B ⊗[A] F}
    (hf : δ.IsEquivariant (baseComodule ρ F hassoc hcounit) f) :
    ∃! φ : δ.equivariantElements ρ →ₗ[A] F, ∀ e : δ.equivariantElements ρ,
      (1 : B) ⊗ₜ[A] φ e = f.liftBaseChange B (e : B ⊗[k] V) := by
  have h : ∀ e : δ.equivariantElements ρ, ∃! y : F,
      (1 : B) ⊗ₜ[A] y = f.liftBaseChange B (e : B ⊗[k] V) := fun e ↦ by
    refine exists_of_baseCoact_eq ρ F hsh ?_
    rw [baseCoact_liftBaseChange δ ρ F hf, (mem_equivariantElements_iff δ ρ _).1 e.2,
      LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply]
  choose φ hφ hφ' using h
  have hinj := Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) F
  refine ⟨{ toFun := φ, map_add' := fun e e' ↦ hinj ?_, map_smul' := fun a e ↦ hinj ?_ },
    fun e ↦ hφ e, fun ψ hψ ↦ LinearMap.ext fun e ↦ hφ' e _ (hψ e)⟩
  · simp only [TensorProduct.mk_apply, map_add, hφ, Submodule.coe_add]
  · simp only [TensorProduct.mk_apply, tmul_smul, hφ, Submodule.coe_smul, RingHom.id_apply]
    exact ((f.liftBaseChange B).restrictScalars A).map_smul a (e : B ⊗[k] V)

include hassoc hcounit hsh in
/-- Every map from the twist of `V` to `F` comes from exactly one equivariant map from `V` to
`B ⊗ F`. -/
theorem existsUnique_equivariant [Module.FaithfullyFlat A B] [Module.Flat k B]
    (φ : δ.equivariantElements ρ →ₗ[A] F) :
    ∃! f : V →ₗ[k] B ⊗[A] F, δ.IsEquivariant (baseComodule ρ F hassoc hcounit) f ∧
      ∀ e : δ.equivariantElements ρ,
        (1 : B) ⊗ₜ[A] φ e = f.liftBaseChange B (e : B ⊗[k] V) := by
  let μ := LinearEquiv.ofBijective ((δ.equivariantElements ρ).subtype.liftBaseChange B)
    (δ.bijective_liftBaseChange_equivariantElements ρ hassoc hcounit hsh)
  have hμ : ∀ e : δ.equivariantElements ρ, μ (1 ⊗ₜ e) = (e : B ⊗[k] V) := fun e ↦ by simp [μ]
  let ψ : B ⊗[k] V →ₗ[B] B ⊗[A] F := φ.baseChange B ∘ₗ μ.symm.toLinearMap
  let f : V →ₗ[k] B ⊗[A] F := ψ.restrictScalars k ∘ₗ TensorProduct.mk k B V 1
  have hfψ : f.liftBaseChange B = ψ := by
    ext v
    simp [f]
  have hψ : ∀ e : δ.equivariantElements ρ, ψ (e : B ⊗[k] V) = 1 ⊗ₜ φ e := fun e ↦ by
    rw [← hμ e]
    simp [ψ]
  have hequiv : ∀ x, (ψ.restrictScalars k).rTensor H (diagonalCoact δ ρ x) =
      baseCoact ρ F (ψ x) := fun x ↦ by
    obtain ⟨z, rfl⟩ := μ.surjective x
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b e =>
      have hbe : μ (b ⊗ₜ e) = b • (e : B ⊗[k] V) := by simp [μ]
      rw [hbe, diagonalCoact_smul, rTensor_dot, map_smul, baseCoact_smul,
        (mem_equivariantElements_iff δ ρ _).1 e.2, LinearMap.rTensor_tmul,
        LinearMap.restrictScalars_apply, hψ, baseCoact_tmul, map_one,
        Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul]
      rfl
  refine ⟨f, ⟨?_, fun e ↦ by rw [hfψ, hψ]⟩, ?_⟩
  · refine LinearMap.ext fun v ↦ ?_
    have h := hequiv (1 ⊗ₜ v)
    rw [diagonalCoact_tmul, map_one, dot_one, ← LinearMap.rTensor_comp_apply] at h
    exact h
  · rintro g ⟨-, hg⟩
    have : g.liftBaseChange B = ψ := by
      refine LinearMap.ext fun x ↦ ?_
      obtain ⟨z, rfl⟩ := μ.surjective x
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul b e =>
        have hbe : μ (b ⊗ₜ e) = b • (e : B ⊗[k] V) := by simp [μ]
        rw [hbe, map_smul, map_smul, ← hg, hψ]
    refine LinearMap.ext fun v ↦ ?_
    have h := LinearMap.congr_fun this (1 ⊗ₜ v)
    simpa [f] using h

variable [Module.FaithfullyFlat A B] [Module.Flat k B]

/-- **The twist by a torsor is left adjoint to the base change to the torsor**: the `A`-linear maps
from the twist of `V` to `F` are the equivariant maps from `V` to `B ⊗ F`. -/
def homEquiv : (δ.equivariantElements ρ →ₗ[A] F) ≃
    {f : V →ₗ[k] B ⊗[A] F // δ.IsEquivariant (baseComodule ρ F hassoc hcounit) f} where
  toFun φ := ⟨(existsUnique_equivariant δ ρ F hassoc hcounit hsh φ).choose,
    (existsUnique_equivariant δ ρ F hassoc hcounit hsh φ).choose_spec.1.1⟩
  invFun f := (existsUnique_ofEquivariant δ ρ F hassoc hcounit hsh f.2).choose
  left_inv φ := ((existsUnique_ofEquivariant δ ρ F hassoc hcounit hsh
    (existsUnique_equivariant δ ρ F hassoc hcounit hsh φ).choose_spec.1.1).choose_spec.2 φ
      (existsUnique_equivariant δ ρ F hassoc hcounit hsh φ).choose_spec.1.2).symm
  right_inv f := Subtype.ext
    ((existsUnique_equivariant δ ρ F hassoc hcounit hsh _).choose_spec.2 f.1
      ⟨f.2, (existsUnique_ofEquivariant δ ρ F hassoc hcounit hsh f.2).choose_spec.1⟩).symm

/-- The equation that ties the two sides of the adjunction. -/
theorem homEquiv_apply (φ : δ.equivariantElements ρ →ₗ[A] F) (e : δ.equivariantElements ρ) :
    (1 : B) ⊗ₜ[A] φ e =
      (homEquiv δ ρ F hassoc hcounit hsh φ).1.liftBaseChange B (e : B ⊗[k] V) :=
  (existsUnique_equivariant δ ρ F hassoc hcounit hsh φ).choose_spec.1.2 e

/-- The equation determines the equivariant map. -/
theorem eq_homEquiv {φ : δ.equivariantElements ρ →ₗ[A] F} {f : V →ₗ[k] B ⊗[A] F}
    (hf : δ.IsEquivariant (baseComodule ρ F hassoc hcounit) f)
    (h : ∀ e : δ.equivariantElements ρ,
      (1 : B) ⊗ₜ[A] φ e = f.liftBaseChange B (e : B ⊗[k] V)) :
    f = (homEquiv δ ρ F hassoc hcounit hsh φ).1 :=
  (existsUnique_equivariant δ ρ F hassoc hcounit hsh φ).choose_spec.2 f ⟨hf, h⟩

variable {F} in
/-- The adjunction is natural in the module. -/
theorem homEquiv_comp {F' : Type*} [AddCommGroup F'] [Module A F'] (g : F →ₗ[A] F')
    (φ : δ.equivariantElements ρ →ₗ[A] F) :
    (homEquiv δ ρ F' hassoc hcounit hsh (g ∘ₗ φ)).1 =
      (g.lTensor B).restrictScalars k ∘ₗ (homEquiv δ ρ F hassoc hcounit hsh φ).1 := by
  refine (eq_homEquiv δ ρ F' hassoc hcounit hsh (RightComodule.IsEquivariant.comp
    (isEquivariant_lTensor ρ hassoc hcounit g) (homEquiv δ ρ F hassoc hcounit hsh φ).2)
      fun e ↦ ?_).symm
  have h : ((g.lTensor B).restrictScalars k ∘ₗ
      (homEquiv δ ρ F hassoc hcounit hsh φ).1).liftBaseChange B =
        g.baseChange B ∘ₗ (homEquiv δ ρ F hassoc hcounit hsh φ).1.liftBaseChange B := by
    ext v
    simp [LinearMap.baseChange_eq_ltensor]
  rw [h, LinearMap.comp_apply, LinearMap.comp_apply, ← homEquiv_apply, LinearMap.baseChange_tmul]

/-- The adjunction is natural in the representation. -/
theorem homEquiv_restrict {V' : Type*} [AddCommGroup V'] [Module k V'] {δ' : RightComodule k H V'}
    {h : V' →ₗ[k] V} (hh : h.rTensor H ∘ₗ δ'.coact = δ.coact ∘ₗ h)
    (φ : δ.equivariantElements ρ →ₗ[A] F) :
    (homEquiv δ' ρ F hassoc hcounit hsh (φ ∘ₗ (AlgebraTensorModule.lTensor A B h).restrict
      fun _ ↦ δ'.map_mem_equivariantElements ρ hh)).1 =
        (homEquiv δ ρ F hassoc hcounit hsh φ).1 ∘ₗ h := by
  refine (eq_homEquiv δ' ρ F hassoc hcounit hsh (RightComodule.IsEquivariant.comp
    (homEquiv δ ρ F hassoc hcounit hsh φ).2 hh) fun e ↦ ?_).symm
  have h' : ((homEquiv δ ρ F hassoc hcounit hsh φ).1 ∘ₗ h).liftBaseChange B =
      (homEquiv δ ρ F hassoc hcounit hsh φ).1.liftBaseChange B ∘ₗ
        AlgebraTensorModule.lTensor B B h := by
    ext v
    simp
  rw [h', LinearMap.comp_apply]
  exact homEquiv_apply δ ρ F hassoc hcounit hsh φ _

end ComplementaryLemmas.TorsorTwist
