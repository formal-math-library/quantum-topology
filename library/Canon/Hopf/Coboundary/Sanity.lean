/-
Tests for coboundary structures on Hopf algebras.
-/
import Canon.Hopf.Coboundary
import Canon.Hopf.Quasitriangular
import Canon.Lemmas.Hopf.RepBraiding
import Canon.Lemmas.Hopf.RMatrixExamples

/-!
# Tests for `Hopf.CoboundaryStructure`

Drinfeld's form: the coboundary structures of a Hopf algebra `A` are the families of braidings
`v ⊗ w ↦ flip (R (v ⊗ w))` of the two-tensors `R` with `R Δ(x) = Δᵒᵖ(x) R`, `R₂₁ R = 1` and
`R₁₂ (Δ ⊗ id)(R) = R₂₃ (id ⊗ Δ)(R)` (`exists_b_eq_braidMap_iff`); every structure is given by
its universal element (`b_eq_braidMap`), the flip of the image of `1 ⊗ 1` for the regular
representation, and is determined by its maps.

Examples: every triangular Hopf algebra, among them Sweedler's four-dimensional Hopf algebra,
which is not cocommutative; the flips on a cocommutative Hopf algebra, and on no other (the
degenerate case `R = 1`); the negative of a coboundary structure.
Non-examples: the flips on Sweedler's Hopf algebra; twice the flip on the field `ℚ`.
Properties: the maps are bijective; the scalar `(ε ⊗ ε)(R)` squares to `1` and changes sign with
the structure, so that no normalisation by the counit holds.
-/

namespace Hopf.CoboundaryStructure

open TensorProduct

universe w u v

section TwoTensor

variable {k : Type u} {A : Type v} [CommRing k] [Ring A] [HopfAlgebra k A]
  {U V W : Type w} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The braiding of a two-tensor `R` with `R Δ(x) = Δᵒᵖ(x) R` is a homomorphism of
representations. -/
theorem isRepHom_braidMap_of_mul_comul {R : A ⊗[k] A}
    (h : ∀ x : A, R * Coalgebra.comul (R := k) x =
      TensorProduct.comm k A A (Coalgebra.comul (R := k) x) * R)
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    IsRepHom (tensorRep ρ σ) (tensorRep σ ρ) (braidMap R ρ σ) := by
  intro a
  change ((TensorProduct.comm k V W).toLinearMap ∘ₗ extTensorRep ρ σ R) ∘ₗ
    extTensorRep ρ σ (Coalgebra.comul a) =
      extTensorRep σ ρ (Coalgebra.comul a) ∘ₗ
        ((TensorProduct.comm k V W).toLinearMap ∘ₗ extTensorRep ρ σ R)
  rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← map_mul, h, map_mul,
    Module.End.mul_eq_comp, ← LinearMap.comp_assoc, comm_comp_extTensorRep_flip,
    LinearMap.comp_assoc]

/-- The map `(u ⊗ v) ⊗ w ↦ w ⊗ (v ⊗ u)` that reverses a threefold tensor product. -/
noncomputable def reverse (k : Type u) (U V W : Type w) [CommRing k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] :
    (U ⊗[k] V) ⊗[k] W ≃ₗ[k] W ⊗[k] (V ⊗[k] U) :=
  (TensorProduct.comm k (U ⊗[k] V) W).trans
    (TensorProduct.congr (LinearEquiv.refl k W) (TensorProduct.comm k U V))

/-- The right side of the coboundary identity for braidings of two-tensors: the action of
`X₁₂ T` on `(U ⊗ V) ⊗ W` followed by the reversal. -/
theorem lTensor_braidMap_comp (ρ : A →ₐ[k] Module.End k U) (σ : A →ₐ[k] Module.End k V)
    (τ : A →ₐ[k] Module.End k W) (X : A ⊗[k] A) (T : (A ⊗[k] A) ⊗[k] A) :
    (braidMap X ρ σ).lTensor W ∘ₗ (TensorProduct.comm k (U ⊗[k] V) W).toLinearMap ∘ₗ
        extTensorRep (extTensorRep ρ σ) τ T =
      (reverse k U V W).toLinearMap ∘ₗ extTensorRep (extTensorRep ρ σ) τ (leg12 k X * T) := by
  induction X using TensorProduct.induction_on with
  | zero => simp [braidMap_zero]
  | add x y hx hy =>
    simp only [braidMap_add, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add,
      map_add, add_mul, hx, hy]
  | tmul a b =>
    induction T using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, LinearMap.comp_add, hx, hy]
    | tmul t c =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [TensorProduct.add_tmul, map_add, mul_add, LinearMap.comp_add, hx, hy]
      | tmul d e =>
        ext u v w
        simp [leg12, braidMap, reverse, Module.endTensorEndAlgHom_apply, extTensorRep]

/-- The left side of the coboundary identity for braidings of two-tensors: the action of
`X₂₃ T` on `(U ⊗ V) ⊗ W` followed by the reversal, for `T` read in `A ⊗ (A ⊗ A)`. -/
theorem rTensor_braidMap_comp (ρ : A →ₐ[k] Module.End k U) (σ : A →ₐ[k] Module.End k V)
    (τ : A →ₐ[k] Module.End k W) (X : A ⊗[k] A) (T : A ⊗[k] (A ⊗[k] A)) :
    (TensorProduct.assoc k W V U).toLinearMap ∘ₗ (braidMap X σ τ).rTensor U ∘ₗ
        (TensorProduct.comm k U (V ⊗[k] W)).toLinearMap ∘ₗ extTensorRep ρ (extTensorRep σ τ) T ∘ₗ
          (TensorProduct.assoc k U V W).toLinearMap =
      (reverse k U V W).toLinearMap ∘ₗ
        extTensorRep (extTensorRep ρ σ) τ (leg23 k X * (TensorProduct.assoc k A A A).symm T) := by
  induction X using TensorProduct.induction_on with
  | zero => simp [braidMap_zero]
  | add x y hx hy =>
    simp only [braidMap_add, LinearMap.rTensor_add, LinearMap.add_comp, LinearMap.comp_add,
      map_add, add_mul, hx, hy]
  | tmul a b =>
    induction T using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, mul_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
    | tmul c t =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, map_add, mul_add, LinearMap.comp_add,
          LinearMap.add_comp, hx, hy]
      | tmul d e =>
        ext u v w
        simp [leg23, braidMap, reverse, Module.endTensorEndAlgHom_apply, extTensorRep]

/-- The action of a two-tensor on `(U ⊗ V) ⊗ W`, with the tensor product representation on the
first factor, is the action of its image under `Δ ⊗ id`. -/
theorem extTensorRep_tensorRep_left (ρ : A →ₐ[k] Module.End k U) (σ : A →ₐ[k] Module.End k V)
    (τ : A →ₐ[k] Module.End k W) (X : A ⊗[k] A) :
    extTensorRep (tensorRep ρ σ) τ X =
      extTensorRep (extTensorRep ρ σ) τ ((Coalgebra.comul (R := k) (A := A)).rTensor A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [tensorRep_eq_extTensorRep]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-- The action of a two-tensor on `U ⊗ (V ⊗ W)`, with the tensor product representation on the
second factor, is the action of its image under `id ⊗ Δ`. -/
theorem extTensorRep_tensorRep_right (ρ : A →ₐ[k] Module.End k U) (σ : A →ₐ[k] Module.End k V)
    (τ : A →ₐ[k] Module.End k W) (X : A ⊗[k] A) :
    extTensorRep ρ (tensorRep σ τ) X =
      extTensorRep ρ (extTensorRep σ τ) ((Coalgebra.comul (R := k) (A := A)).lTensor A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [tensorRep_eq_extTensorRep]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-- The two sides of the coboundary identity for the braiding of a two-tensor `R`: they are the
actions of `R₂₃ (id ⊗ Δ)(R)` and of `R₁₂ (Δ ⊗ id)(R)` on `(U ⊗ V) ⊗ W`, followed by the
reversal. -/
theorem cactus_braidMap_iff (R : A ⊗[k] A) (ρ : A →ₐ[k] Module.End k U)
    (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) :
    ((TensorProduct.assoc k W V U).toLinearMap ∘ₗ (braidMap R σ τ).rTensor U ∘ₗ
        braidMap R ρ (tensorRep σ τ) ∘ₗ (TensorProduct.assoc k U V W).toLinearMap =
      (braidMap R ρ σ).lTensor W ∘ₗ braidMap R (tensorRep ρ σ) τ) ↔
    extTensorRep (extTensorRep ρ σ) τ (leg23 k R * (TensorProduct.assoc k A A A).symm
        ((Coalgebra.comul (R := k) (A := A)).lTensor A R)) =
      extTensorRep (extTensorRep ρ σ) τ
        (leg12 k R * (Coalgebra.comul (R := k) (A := A)).rTensor A R) := by
  have h1 : (TensorProduct.assoc k W V U).toLinearMap ∘ₗ (braidMap R σ τ).rTensor U ∘ₗ
      braidMap R ρ (tensorRep σ τ) ∘ₗ (TensorProduct.assoc k U V W).toLinearMap =
      (reverse k U V W).toLinearMap ∘ₗ extTensorRep (extTensorRep ρ σ) τ
        (leg23 k R * (TensorProduct.assoc k A A A).symm
          ((Coalgebra.comul (R := k) (A := A)).lTensor A R)) := by
    rw [← rTensor_braidMap_comp, ← extTensorRep_tensorRep_right]
    rfl
  have h2 : (braidMap R ρ σ).lTensor W ∘ₗ braidMap R (tensorRep ρ σ) τ =
      (reverse k U V W).toLinearMap ∘ₗ extTensorRep (extTensorRep ρ σ) τ
        (leg12 k R * (Coalgebra.comul (R := k) (A := A)).rTensor A R) := by
    rw [← lTensor_braidMap_comp, ← extTensorRep_tensorRep_left]
    rfl
  rw [h1, h2]
  constructor
  · intro h
    exact LinearMap.ext fun x => (reverse k U V W).injective (LinearMap.congr_fun h x)
  · intro h
    rw [h]

end TwoTensor

section OfElement

variable {k : Type u} {A : Type v} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The coboundary structure of a two-tensor `R` with `R Δ(x) = Δᵒᵖ(x) R`, `R₂₁ R = 1` and
`R₁₂ (Δ ⊗ id)(R) = R₂₃ (id ⊗ Δ)(R)`: the family of the braidings `v ⊗ w ↦ flip (R (v ⊗ w))`. -/
noncomputable def ofElement (R : A ⊗[k] A)
    (h₁ : ∀ x : A, R * Coalgebra.comul (R := k) x =
      TensorProduct.comm k A A (Coalgebra.comul (R := k) x) * R)
    (h₂ : TensorProduct.comm k A A R * R = 1)
    (h₃ : leg12 k R * (Coalgebra.comul (R := k) (A := A)).rTensor A R =
      leg23 k R * (TensorProduct.assoc k A A A).symm
        ((Coalgebra.comul (R := k) (A := A)).lTensor A R)) :
    CoboundaryStructure.{w} k A where
  b ρ σ := braidMap R ρ σ
  isRepHom ρ σ := isRepHom_braidMap_of_mul_comul h₁ ρ σ
  natural _ _ hf hg := braidMap_natural R hf hg
  comp_swap ρ σ := by
    rw [braidMap_comp_braidMap, h₂, map_one]
    rfl
  cactus ρ σ τ := by
    rw [cactus_braidMap_iff, h₃]

end OfElement

section Regular

variable {k : Type u} {A : Type v} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- On the tensor square of the regular representation a two-tensor acts by left
multiplication. -/
theorem extTensorRep_lmul_apply (X Y : A ⊗[k] A) :
    extTensorRep (Algebra.lmul k A) (Algebra.lmul k A) X Y = X * Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_mul]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, mul_add]
    | tmul c d => simp

/-- On the tensor cube of the regular representation a three-tensor sends `(1 ⊗ 1) ⊗ 1` to
itself. -/
theorem extTensorRep_lmul_lmul_apply (T : (A ⊗[k] A) ⊗[k] A) :
    extTensorRep (extTensorRep (Algebra.lmul k A) (Algebra.lmul k A)) (Algebra.lmul k A) T
      ((1 ⊗ₜ[k] 1) ⊗ₜ[k] 1) = T := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]
  | tmul t c =>
    rw [extTensorRep_tmul, TensorProduct.map_tmul, extTensorRep_lmul_apply,
      ← Algebra.TensorProduct.one_def, mul_one]
    simp

/-- The flip of the flip of a two-tensor. -/
theorem comm_comm (X : A ⊗[k] A) : TensorProduct.comm k A A (TensorProduct.comm k A A X) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b => rfl

variable {V W : Type v} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The orbit map `a ↦ ρ a v` of a vector, a homomorphism from the regular representation. -/
noncomputable def orbit (ρ : A →ₐ[k] Module.End k V) (v : V) : A →ₗ[k] V :=
  (LinearMap.applyₗ v).comp ρ.toLinearMap

/-- The orbit map is a homomorphism of representations from the regular representation. -/
theorem isRepHom_orbit (ρ : A →ₐ[k] Module.End k V) (v : V) :
    IsRepHom (Algebra.lmul k A) ρ (orbit ρ v) := by
  intro a
  ext x
  simp [orbit]

/-- The tensor product of two orbit maps sends a two-tensor to its action on the two vectors. -/
theorem map_orbit (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) (v : V) (w : W)
    (X : A ⊗[k] A) :
    TensorProduct.map (orbit ρ v) (orbit σ w) X = extTensorRep ρ σ X (v ⊗ₜ[k] w) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy]
  | tmul a b => simp [orbit]

/-- The universal element of a coboundary structure: the flip of the image of `1 ⊗ 1` under the
map `b` of the regular representation with itself. -/
noncomputable def element (c : CoboundaryStructure.{v} k A) : A ⊗[k] A :=
  TensorProduct.comm k A A (c.b (Algebra.lmul k A) (Algebra.lmul k A) (1 ⊗ₜ[k] 1))

/-- Every coboundary structure is given by its universal element `R`: the map `b_{V,W}` is the
action of `R` followed by the flip. -/
theorem b_eq_braidMap (c : CoboundaryStructure.{v} k A) (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) : c.b ρ σ = braidMap c.element ρ σ := by
  ext v w
  have h := LinearMap.congr_fun
    (c.natural (orbit ρ v) (orbit σ w) (isRepHom_orbit ρ v) (isRepHom_orbit σ w)) (1 ⊗ₜ[k] 1)
  have h1 : c.b (Algebra.lmul k A) (Algebra.lmul k A) (1 ⊗ₜ[k] 1) =
      TensorProduct.comm k A A c.element := (comm_comm _).symm
  have h2 : ∀ X : A ⊗[k] A, TensorProduct.map (orbit σ w) (orbit ρ v)
      (TensorProduct.comm k A A X) =
        TensorProduct.comm k V W (TensorProduct.map (orbit ρ v) (orbit σ w) X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, h2, map_orbit, map_orbit] at h
  simpa [braidMap] using h

/-- The universal element `R` of a coboundary structure satisfies `R Δ(x) = Δᵒᵖ(x) R`. -/
theorem element_mul_comul (c : CoboundaryStructure.{v} k A) (x : A) :
    c.element * Coalgebra.comul (R := k) x =
      TensorProduct.comm k A A (Coalgebra.comul (R := k) x) * c.element := by
  have h := LinearMap.congr_fun (c.isRepHom (Algebra.lmul k A) (Algebra.lmul k A) x) (1 ⊗ₜ[k] 1)
  rw [b_eq_braidMap] at h
  simp only [LinearMap.comp_apply, tensorRep_eq_extTensorRep, braidMap, LinearEquiv.coe_coe,
    extTensorRep_lmul_apply] at h
  rw [← Algebra.TensorProduct.one_def, mul_one, mul_one] at h
  have h' := congrArg (TensorProduct.comm k A A) h
  rw [comm_comm, comm_mul, comm_comm] at h'
  exact h'

/-- The universal element `R` of a coboundary structure satisfies `R₂₁ R = 1`. -/
theorem comm_element_mul_element (c : CoboundaryStructure.{v} k A) :
    TensorProduct.comm k A A c.element * c.element = 1 := by
  have h := LinearMap.congr_fun (c.comp_swap (Algebra.lmul k A) (Algebra.lmul k A)) (1 ⊗ₜ[k] 1)
  rw [b_eq_braidMap, braidMap_comp_braidMap, extTensorRep_lmul_apply,
    ← Algebra.TensorProduct.one_def, mul_one] at h
  exact h

/-- The universal element `R` of a coboundary structure satisfies
`R₁₂ (Δ ⊗ id)(R) = R₂₃ (id ⊗ Δ)(R)`. -/
theorem element_cocycle (c : CoboundaryStructure.{v} k A) :
    leg12 k c.element * (Coalgebra.comul (R := k) (A := A)).rTensor A c.element =
      leg23 k c.element * (TensorProduct.assoc k A A A).symm
        ((Coalgebra.comul (R := k) (A := A)).lTensor A c.element) := by
  have h := c.cactus (Algebra.lmul k A) (Algebra.lmul k A) (Algebra.lmul k A)
  simp only [b_eq_braidMap] at h
  rw [cactus_braidMap_iff] at h
  have h' := LinearMap.congr_fun h ((1 ⊗ₜ[k] 1) ⊗ₜ[k] 1)
  rw [extTensorRep_lmul_lmul_apply, extTensorRep_lmul_lmul_apply] at h'
  exact h'.symm

/-- Drinfeld's form of a coboundary Hopf algebra: the coboundary structures are the families of
braidings of the two-tensors `R` with `R Δ(x) = Δᵒᵖ(x) R`, `R₂₁ R = 1` and
`R₁₂ (Δ ⊗ id)(R) = R₂₃ (id ⊗ Δ)(R)`. No normalisation by the counit is asked. -/
theorem exists_b_eq_braidMap_iff (R : A ⊗[k] A) :
    (∃ c : CoboundaryStructure.{v} k A, ∀ {V W : Type v} [AddCommGroup V] [Module k V]
        [AddCommGroup W] [Module k W] (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W),
        c.b ρ σ = braidMap R ρ σ) ↔
      (∀ x : A, R * Coalgebra.comul (R := k) x =
        TensorProduct.comm k A A (Coalgebra.comul (R := k) x) * R) ∧
      TensorProduct.comm k A A R * R = 1 ∧
      leg12 k R * (Coalgebra.comul (R := k) (A := A)).rTensor A R =
        leg23 k R * (TensorProduct.assoc k A A A).symm
          ((Coalgebra.comul (R := k) (A := A)).lTensor A R) := by
  constructor
  · rintro ⟨c, hc⟩
    have hR : c.element = R := by
      rw [element, hc, braidMap, LinearMap.comp_apply, extTensorRep_lmul_apply,
        ← Algebra.TensorProduct.one_def, mul_one]
      exact comm_comm R
    rw [← hR]
    exact ⟨c.element_mul_comul, c.comm_element_mul_element, c.element_cocycle⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨ofElement R h₁ h₂ h₃, fun _ _ => rfl⟩

end Regular

section Properties

variable {k : Type u} {A : Type v} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- A coboundary structure is determined by its maps. -/
theorem ext_b {c c' : CoboundaryStructure.{w} k A}
    (h : ∀ {V W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W), c.b ρ σ = c'.b ρ σ) :
    c = c' := by
  cases c
  cases c'
  congr
  funext V W _ _ _ _ ρ σ
  exact h ρ σ

variable {V W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The maps of a coboundary structure are injective. -/
theorem b_injective (c : CoboundaryStructure.{w} k A) (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) : Function.Injective (c.b ρ σ) := by
  intro x y h
  have h1 := congrArg (c.b σ ρ) h
  have h2 := c.comp_swap σ ρ
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, h2] at h1
  exact h1

/-- The maps of a coboundary structure are bijective, with inverse the map of the pair taken in
the other order. -/
theorem b_bijective (c : CoboundaryStructure.{w} k A) (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) : Function.Bijective (c.b ρ σ) :=
  ⟨c.b_injective ρ σ, fun y => ⟨c.b σ ρ y, LinearMap.congr_fun (c.comp_swap ρ σ) y⟩⟩

/-- The negative of a coboundary structure: all the maps `b_{V,W}` change sign. -/
def neg (c : CoboundaryStructure.{w} k A) : CoboundaryStructure.{w} k A where
  b ρ σ := -c.b ρ σ
  isRepHom ρ σ a := by rw [LinearMap.neg_comp, LinearMap.comp_neg, c.isRepHom ρ σ a]
  natural f g hf hg := by rw [LinearMap.neg_comp, LinearMap.comp_neg, c.natural f g hf hg]
  comp_swap ρ σ := by rw [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, c.comp_swap]
  cactus ρ σ τ := by
    simp only [LinearMap.rTensor_neg, LinearMap.lTensor_neg, LinearMap.neg_comp,
      LinearMap.comp_neg, neg_neg]
    exact c.cactus ρ σ τ

/-- With a coboundary structure its negative is one too: the sign of the maps is not fixed. -/
theorem exists_b_eq_neg (c : CoboundaryStructure.{w} k A) :
    ∃ c' : CoboundaryStructure.{w} k A, ∀ {V W : Type w} [AddCommGroup V] [Module k V]
      [AddCommGroup W] [Module k W] (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W),
      c'.b ρ σ = -c.b ρ σ :=
  ⟨c.neg, fun _ _ => rfl⟩

end Properties

section Examples

variable {k : Type u} {A : Type v} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- A triangular Hopf algebra is a coboundary Hopf algebra: the braidings of a triangular
structure `R` form a coboundary structure. -/
theorem exists_of_isTriangular {R : A ⊗[k] A} (hR : IsTriangular k R) :
    ∃ c : CoboundaryStructure.{w} k A, ∀ {V W : Type w} [AddCommGroup V] [Module k V]
      [AddCommGroup W] [Module k W] (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W),
      c.b ρ σ = braidMap R ρ σ := by
  refine ⟨ofElement R hR.mul_comul hR.flip_mul ?_, fun _ _ => rfl⟩
  rw [hR.comul_fst, hR.comul_snd, ← mul_assoc, ← mul_assoc, hR.toIsUniversalRMatrix.yangBaxter]

/-- On a cocommutative Hopf algebra the flips `v ⊗ w ↦ w ⊗ v` form a coboundary structure. -/
theorem exists_b_eq_comm [Coalgebra.IsCocomm k A] :
    ∃ c : CoboundaryStructure.{w} k A, ∀ {V W : Type w} [AddCommGroup V] [Module k V]
      [AddCommGroup W] [Module k W] (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W),
      c.b ρ σ = (TensorProduct.comm k V W).toLinearMap := by
  have h : IsTriangular k (1 : A ⊗[k] A) :=
    ⟨isUniversalRMatrix_one_iff.2 fun x => Coalgebra.comm_comul k x, by rw [comm_one, mul_one]⟩
  obtain ⟨c, hc⟩ := exists_of_isTriangular.{w} h
  refine ⟨c, fun ρ σ => ?_⟩
  rw [hc, braidMap, map_one]
  rfl

/-- The degenerate case `R = 1`: the flips form a coboundary structure only on a cocommutative
Hopf algebra. -/
theorem comm_comul_of_b_eq_comm (c : CoboundaryStructure.{v} k A)
    (h : ∀ {V W : Type v} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W),
      c.b ρ σ = (TensorProduct.comm k V W).toLinearMap) (x : A) :
    TensorProduct.comm k A A (Coalgebra.comul (R := k) x) = Coalgebra.comul (R := k) x := by
  have h1 := LinearMap.congr_fun (c.isRepHom (Algebra.lmul k A) (Algebra.lmul k A) x) (1 ⊗ₜ[k] 1)
  rw [h] at h1
  simp only [LinearMap.comp_apply, tensorRep_eq_extTensorRep, LinearEquiv.coe_coe,
    extTensorRep_lmul_apply] at h1
  rw [TensorProduct.comm_tmul, ← Algebra.TensorProduct.one_def, mul_one] at h1
  exact h1

/-- Sweedler's four-dimensional Hopf algebra, which is not cocommutative, is a coboundary Hopf
algebra, by the braidings of each of its triangular structures `R_α`. -/
theorem exists_sweedler (a : ℚ) :
    ∃ c : CoboundaryStructure.{0} ℚ (Sweedler ℚ), ∀ {V W : Type} [AddCommGroup V] [Module ℚ V]
      [AddCommGroup W] [Module ℚ W] (ρ : Sweedler ℚ →ₐ[ℚ] Module.End ℚ V)
      (σ : Sweedler ℚ →ₐ[ℚ] Module.End ℚ W),
      c.b ρ σ = braidMap (Sweedler.rMatrix (2⁻¹ : ℚ) a) ρ σ :=
  exists_of_isTriangular (Sweedler.isTriangular_rMatrix (by norm_num) a)

/-- The flips do not form a coboundary structure on Sweedler's Hopf algebra. -/
theorem not_exists_sweedler_b_eq_comm :
    ¬ ∃ c : CoboundaryStructure.{0} ℚ (Sweedler ℚ), ∀ {V W : Type} [AddCommGroup V]
      [Module ℚ V] [AddCommGroup W] [Module ℚ W] (ρ : Sweedler ℚ →ₐ[ℚ] Module.End ℚ V)
      (σ : Sweedler ℚ →ₐ[ℚ] Module.End ℚ W), c.b ρ σ = (TensorProduct.comm ℚ V W).toLinearMap := by
  rintro ⟨c, h⟩
  exact Sweedler.comm_comul_x_ne one_ne_zero (comm_comul_of_b_eq_comm c h Sweedler.x)

/-- Twice the flip is not a map of a coboundary structure: on the field `ℚ`, a Hopf algebra over
itself, no coboundary structure has twice the flip of `ℚ ⊗ ℚ` as its map. -/
theorem not_exists_b_eq_two_smul_comm :
    ¬ ∃ c : CoboundaryStructure.{0} ℚ ℚ, c.b (Algebra.lmul ℚ ℚ) (Algebra.lmul ℚ ℚ) =
      (2 : ℚ) • (TensorProduct.comm ℚ ℚ ℚ).toLinearMap := by
  rintro ⟨c, h⟩
  have h1 := LinearMap.congr_fun (c.comp_swap (Algebra.lmul ℚ ℚ) (Algebra.lmul ℚ ℚ)) (1 ⊗ₜ[ℚ] 1)
  rw [h] at h1
  have h2 := congrArg (TensorProduct.lid ℚ ℚ) h1
  simp at h2
  norm_num at h2

/-- The universal element of the negative of a coboundary structure. -/
theorem element_neg (c : CoboundaryStructure.{v} k A) : c.neg.element = -c.element := by
  simp [element, neg]

/-- The scalar `(ε ⊗ ε)(R)` of the universal element `R` of a coboundary structure squares to
`1`; it is not asked to be `1`, and the negative structure has the opposite scalar. -/
theorem counit_element_mul_self (c : CoboundaryStructure.{v} k A) :
    Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A)
        (Bialgebra.counitAlgHom k A) c.element) *
      Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A)
        (Bialgebra.counitAlgHom k A) c.element) = 1 := by
  have h : ∀ X : A ⊗[k] A, Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
      (Bialgebra.counitAlgHom k A) (Bialgebra.counitAlgHom k A) (TensorProduct.comm k A A X)) =
      Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A)
        (Bialgebra.counitAlgHom k A) X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [mul_comm]
  have h1 := congrArg (fun X => Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
    (Bialgebra.counitAlgHom k A) (Bialgebra.counitAlgHom k A) X)) c.comm_element_mul_element
  simp only [map_mul, map_one, h] at h1
  exact h1

end Examples

end Hopf.CoboundaryStructure
