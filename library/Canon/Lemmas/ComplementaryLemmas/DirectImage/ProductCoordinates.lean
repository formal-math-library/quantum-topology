import Canon.Lemmas.ComplementaryLemmas.DirectImage.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Coordinates on a product

Coordinates `x_i` on `X` and `y_j` on `Y` are together coordinates on `X × Y`. The transpose of the
volume form `dx dy` on `X × Y` extends that of `dx` on `X` (`prodTranspose_leftOp`) and takes
`∂/∂y_j` to its negative (`prodTranspose_vertDer`). So for these volume forms the direct image along
`X × Y → X` is, in degree zero, the quotient by the images of the `∂/∂y_j` (`prodDirectImageIso`).
-/

noncomputable section

open MulOpposite TensorProduct

universe u

namespace ComplementaryLemmas.DirectImage

variable {k A B : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

variable (B) in
/-- A vector field on `X` as a vector field on `X × Y`. -/
def horDer (θ : Derivation k A A) : Derivation k (A ⊗[k] B) (A ⊗[k] B) :=
  Derivation.mk' (LinearMap.rTensor B θ.toLinearMap) fun x y => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' =>
      rw [add_mul, map_add, hx, hx', map_add, add_smul, smul_add]
      abel
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' =>
        rw [mul_add, map_add, hy, hy', map_add, add_smul, smul_add]
        abel
      | tmul a' b' =>
        simp [mul_comm a' _, mul_comm b' b, TensorProduct.add_tmul]

theorem horDer_tmul (θ : Derivation k A A) (a : A) (b : B) :
    horDer B θ (a ⊗ₜ b) = θ a ⊗ₜ b := rfl

variable {ι κ : Type*} {x : ι → A} {d : ι → Derivation k A A} {y : κ → B}
  {e : κ → Derivation k B B}

/-- The coordinates on a product. -/
abbrev prodFun (x : ι → A) (y : κ → B) : ι ⊕ κ → A ⊗[k] B :=
  Sum.elim (fun i => x i ⊗ₜ 1) fun j => 1 ⊗ₜ y j

/-- The derivations dual to the coordinates on a product. -/
abbrev prodDer (d : ι → Derivation k A A) (e : κ → Derivation k B B) :
    ι ⊕ κ → Derivation k (A ⊗[k] B) (A ⊗[k] B) :=
  Sum.elim (fun i => horDer B (d i)) fun j => vertDer A (e j)

theorem prodDer_prodFun [DecidableEq ι] [DecidableEq κ]
    (hx : ∀ i j, d i (x j) = if i = j then 1 else 0)
    (hy : ∀ i j, e i (y j) = if i = j then 1 else 0) (i j : ι ⊕ κ) :
    prodDer d e i (prodFun (k := k) x y j) = if i = j then 1 else 0 := by
  rcases i with i | i <;> rcases j with j | j
  · change d i (x j) ⊗ₜ 1 = _
    rw [hx]
    split_ifs with h <;> simp_all [Algebra.TensorProduct.one_def]
  · change d i 1 ⊗ₜ y j = _
    simp
  · change x j ⊗ₜ e i 1 = _
    simp
  · change 1 ⊗ₜ e i (y j) = _
    rw [hy]
    split_ifs with h <;> simp_all [Algebra.TensorProduct.one_def]

/-- A vector field on `X × Y` which kills the coordinates of `X` kills the functions on `X`. -/
theorem apply_tmul_one_eq_zero (hx : ∀ θ : Derivation k A A, (∀ i, θ (x i) = 0) → θ = 0)
    (θ : Derivation k (A ⊗[k] B) (A ⊗[k] B)) (h : ∀ i, θ (x i ⊗ₜ 1) = 0) (a : A) :
    θ (a ⊗ₜ 1) = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k B
  let f := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  have hf (a : A) (z : A ⊗[k] B) (i) : f (a ⊗ₜ 1 * z) i = a * f z i := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c b => simp [f]
    | add z w hz hw => simp only [mul_add, map_add, Finsupp.add_apply, hz, hw]
  refine f.injective (Finsupp.ext fun i => ?_)
  let D : Derivation k A A := Derivation.mk'
    ((Finsupp.lapply i ∘ₗ f.toLinearMap) ∘ₗ θ.toLinearMap ∘ₗ (projHom k A B).toLinearMap)
    fun a c => by
      have h1 : ((a * c) ⊗ₜ 1 : A ⊗[k] B) = a ⊗ₜ 1 * c ⊗ₜ 1 := by simp
      change f (θ ((a * c) ⊗ₜ 1)) i = a * f (θ (c ⊗ₜ 1)) i + c * f (θ (a ⊗ₜ 1)) i
      rw [h1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Finsupp.add_apply, hf, hf]
  have hD : D = 0 := hx D fun j => by
    change f (θ (x j ⊗ₜ 1)) i = 0
    rw [h, map_zero, Finsupp.zero_apply]
  rw [map_zero, Finsupp.zero_apply]
  exact DFunLike.congr_fun hD a

/-- A vector field on `X × Y` which kills the coordinates of `Y` kills the functions on `Y`. -/
theorem apply_one_tmul_eq_zero (hy : ∀ θ : Derivation k B B, (∀ i, θ (y i) = 0) → θ = 0)
    (θ : Derivation k (A ⊗[k] B) (A ⊗[k] B)) (h : ∀ i, θ (1 ⊗ₜ y i) = 0) (b : B) :
    θ (1 ⊗ₜ b) = 0 := by
  let e := Algebra.TensorProduct.comm k B A
  let θ' : Derivation k (B ⊗[k] A) (B ⊗[k] A) := Derivation.mk'
    (e.symm.toLinearMap ∘ₗ θ.toLinearMap ∘ₗ e.toLinearMap) fun z w => by
      change e.symm (θ (e (z * w))) = z * e.symm (θ (e w)) + w * e.symm (θ (e z))
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  have h1 : e.symm (θ (1 ⊗ₜ b)) = 0 := apply_tmul_one_eq_zero hy θ' (fun i => by
    change e.symm (θ (1 ⊗ₜ y i)) = 0
    rw [h, map_zero]) b
  exact (map_eq_zero_iff _ e.symm.injective).1 h1

theorem eq_zero_of_prodFun (hx : ∀ θ : Derivation k A A, (∀ i, θ (x i) = 0) → θ = 0)
    (hy : ∀ θ : Derivation k B B, (∀ i, θ (y i) = 0) → θ = 0)
    (θ : Derivation k (A ⊗[k] B) (A ⊗[k] B)) (h : ∀ i, θ (prodFun x y i) = 0) : θ = 0 := by
  refine Derivation.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have h1 : (a ⊗ₜ b : A ⊗[k] B) = a ⊗ₜ 1 * 1 ⊗ₜ b := by simp
    rw [h1, Derivation.leibniz, apply_tmul_one_eq_zero hx θ fun i => h (.inl i),
      apply_one_tmul_eq_zero hy θ fun i => h (.inr i)]
    simp
  | add z w hz hw => rw [map_add, hz, hw, map_add]

/-- If `Q` is the transpose of `P` then `Q ⊗ 1` is the transpose of `P ⊗ 1`. -/
theorem rTensor_mem_adjointGraph (e : κ → Derivation k B B)
    {z : Module.End k A × (Module.End k A)ᵐᵒᵖ} (hz : z ∈ adjointGraph d) :
    (z.1.rTensor B, op (z.2.unop.rTensor B)) ∈ adjointGraph (prodDer d e) := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · have h1 : (Algebra.lmul k A a).rTensor B = Algebra.lmul k (A ⊗[k] B) (a ⊗ₜ 1) :=
        TensorProduct.ext' fun c b => by simp
      change ((Algebra.lmul k A a).rTensor B, op ((Algebra.lmul k A a).rTensor B)) ∈ _
      rw [h1]
      exact lmul_mem_adjointGraph (a ⊗ₜ 1)
    · have h1 : (-derEnd (d i)).rTensor B = -derEnd (horDer B (d i)) := LinearMap.rTensor_neg _
      change (derEnd (horDer B (d i)), op ((-derEnd (d i)).rTensor B)) ∈ _
      rw [h1]
      exact derEnd_mem_adjointGraph (d := prodDer d e) (Sum.inl i)
  | algebraMap r =>
    have h1 : (algebraMap k (Module.End k A) r).rTensor B = algebraMap k _ r :=
      TensorProduct.ext' fun a b => TensorProduct.smul_tmul' r a b
    change ((algebraMap k (Module.End k A) r).rTensor B,
      op ((algebraMap k (Module.End k A) r).rTensor B)) ∈ _
    rw [h1]
    exact Subalgebra.algebraMap_mem _ r
  | add z w _ _ hz hw =>
    convert add_mem hz hw using 1
    exact Prod.ext (LinearMap.rTensor_add B _ _) (congrArg op (LinearMap.rTensor_add B _ _))
  | mul z w _ _ hz hw =>
    convert mul_mem hz hw using 1
    exact Prod.ext (LinearMap.rTensor_comp B _ _) (congrArg op (LinearMap.rTensor_comp B _ _))

variable [CharZero k] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (hx : ∀ i j, d i (x j) = if i = j then 1 else 0)
  (hdx : ∀ θ : Derivation k A A, (∀ i, θ (x i) = 0) → θ = 0)
  (hy : ∀ i j, e i (y j) = if i = j then 1 else 0)
  (hey : ∀ θ : Derivation k B B, (∀ i, θ (y i) = 0) → θ = 0)

/-- The transpose of the volume form `dx dy` on `X × Y`. -/
def prodTranspose : (Algebra.diffOp k (A ⊗[k] B))ᵐᵒᵖ ≃ₐ[k] Algebra.diffOp k (A ⊗[k] B) :=
  coordTranspose (x := prodFun x y) (d := prodDer d e) (prodDer_prodFun hx hy)
    (eq_zero_of_prodFun hdx hey)

/-- The transposes of the volume forms `dx` and `dx dy` agree on the operators of `X`. -/
theorem prodTranspose_leftOp (Q : Algebra.diffOp k A) :
    prodTranspose hx hdx hy hey (op (leftOp B Q)) = leftOp B (coordTranspose hx hdx (op Q)) := by
  have h1 := rTensor_mem_adjointGraph (B := B) e (coordTranspose_mem hx hdx Q)
  have h2 : ((leftOp B Q).1, op (leftOp B (coordTranspose hx hdx (op Q))).1) ∈
      adjointGraph (prodDer d e) := h1
  exact coordTranspose_eq _ _ h2

/-- The transpose of the volume form `dx dy` takes the derivation `∂/∂y_j` to its negative. -/
theorem prodTranspose_vertDer (j : κ) :
    prodTranspose hx hdx hy hey (op (derOp (vertDer A (e j)))) = -derOp (vertDer A (e j)) := by
  have h1 := derEnd_mem_adjointGraph (d := prodDer d e) (Sum.inr j)
  have h2 : ((derOp (vertDer A (e j))).1, op (-derOp (vertDer A (e j))).1) ∈
      adjointGraph (prodDer d e) := h1
  exact coordTranspose_eq _ _ h2

/-- **The direct image along a projection `X × Y → X` in coordinates** is, in degree zero, the
quotient of the module by the images of the `∂/∂y_j`. -/
def prodDirectImageIso [Algebra.FormallySmooth k A] [Algebra.FiniteType k A]
    [Algebra.FormallySmooth k B] [Algebra.FiniteType k B] {s : Algebra.SideChange k (A ⊗[k] B)}
    {t : Algebra.SideChange k A} (hs : s.adjoint = prodTranspose hx hdx hy hey)
    (ht : t.adjoint = coordTranspose hx hdx) (V : ModuleCat.{u} (Algebra.diffOp k (A ⊗[k] B))) :
    (Algebra.directImage s t (projHom k A B)).obj V ≅ ModuleCat.of (Algebra.diffOp k A)
      (baseModule V ⧸ Submodule.span (Algebra.diffOp k A) (Set.range fun z : κ × V =>
        baseMk V (derOp (vertDer A (e z.1)) • z.2))) :=
  directImageProjIso V (fun Q => by rw [hs, ht, prodTranspose_leftOp]) ≪≫
    (Submodule.quotEquivOfEq _ _ (verticalPart_eq_span V s (y := y) (fun θ b => by
      conv_lhs => rw [derivation_eq_sum hy hey θ]
      rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
      rfl) fun j => by rw [hs, prodTranspose_vertDer])).toModuleIso

end ComplementaryLemmas.DirectImage
