import Canon.Hopf.FDRep.RibbonTwist
import Canon.Lemmas.AGS.GraphPresentation.Matrices
import Canon.Lemmas.Hopf.FDRepDual
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Coaction

/-!
# Matrices of the coend algebra of a symmetry

Let `F` be the coend algebra of the finite-dimensional representations of a Hopf algebra `H`.  A map
`j` of `F` into an algebra `L` on which `H` acts gives a matrix with entries in `L` on every
representation with a basis.

## Main definitions

* `AGS.GraphPresentation.Carrier L`: the algebra that underlies an algebra with an action of `H`.
* `AGS.GraphPresentation.entries j V b`: the matrix of `j` on `V`.
-/

universe u v

open CategoryTheory MonoidalCategory MonObj TensorProduct Hopf BraidedCategory
open scoped Kronecker

noncomputable section

namespace AGS.GraphPresentation

/-- The operator of the coaction on the unit object is the identity. -/
theorem operator_coact_unit {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {F : CoendAlgebra C} {L : C} [MonObj L] {f : F.X ⟶ L} (hf : F.one ≫ f = η)
    [i : HasRightDual (𝟙_ C)] : FurtherNotions.ModuliAlgebra.operator
      (FurtherNotions.ModuliAlgebra.coact F (𝟙_ C)) f = 𝟙 (𝟙_ C ⊗ L) := by
  have h : FurtherNotions.ModuliAlgebra.coact F (𝟙_ C) = (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ F.one :=
    (FurtherNotions.ModuliAlgebra.coact_congr _ _ _).trans FurtherNotions.ModuliAlgebra.coact_unit
  calc _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ ((F.one ≫ f) ▷ L ≫ μ) := by
        rw [h, FurtherNotions.ModuliAlgebra.operator]
        monoidal
    _ = _ := by
        rw [hf, MonObj.one_mul]
        monoidal

variable {k : Type u} {H : Type v} [Field k] [Ring H]

section Mon

variable [Bialgebra k H] (L : FDRep k H) [MonObj L]

/-- The ring on the space of an algebra with an action of `H`. -/
@[instance_reducible]
def monRing : Ring L.V :=
  { (inferInstance : AddCommGroup L.V) with
    one := η[L].1 (1 : k)
    mul := fun v w => μ[L].1 (v ⊗ₜ[k] w : L.V ⊗[k] L.V)
    one_mul := fun v => (LinearMap.congr_fun (congrArg Subtype.val (MonObj.one_mul L))
      ((1 : k) ⊗ₜ[k] v : k ⊗[k] L.V)).trans (one_smul k v)
    mul_one := fun v => (LinearMap.congr_fun (congrArg Subtype.val (MonObj.mul_one L))
      (v ⊗ₜ[k] (1 : k) : L.V ⊗[k] k)).trans (one_smul k v)
    mul_assoc := fun v w z => LinearMap.congr_fun (congrArg Subtype.val (MonObj.mul_assoc L))
      (v ⊗ₜ[k] w ⊗ₜ[k] z : (L.V ⊗[k] L.V) ⊗[k] L.V)
    left_distrib := fun v w z => by
      change μ[L].1 (v ⊗ₜ[k] (w + z) : L.V ⊗[k] L.V) = _
      rw [TensorProduct.tmul_add]
      exact map_add μ[L].1 _ _
    right_distrib := fun v w z => by
      change μ[L].1 ((v + w) ⊗ₜ[k] z : L.V ⊗[k] L.V) = _
      rw [TensorProduct.add_tmul]
      exact map_add μ[L].1 _ _
    zero_mul := fun v => by
      change μ[L].1 ((0 : L.V) ⊗ₜ[k] v : L.V ⊗[k] L.V) = _
      rw [TensorProduct.zero_tmul]
      exact map_zero μ[L].1
    mul_zero := fun v => by
      change μ[L].1 (v ⊗ₜ[k] (0 : L.V) : L.V ⊗[k] L.V) = _
      rw [TensorProduct.tmul_zero]
      exact map_zero μ[L].1 }

/-- The algebra on the space of an algebra with an action of `H`. -/
@[instance_reducible]
def monAlgebra : @Algebra k L.V _ (monRing L).toSemiring :=
  letI := monRing L
  Algebra.ofModule
    (fun r v w => by
      change μ[L].1 ((r • v) ⊗ₜ[k] w : L.V ⊗[k] L.V) = _
      rw [← TensorProduct.smul_tmul']
      exact map_smul μ[L].1 _ _)
    (fun r v w => by
      change μ[L].1 (v ⊗ₜ[k] (r • w) : L.V ⊗[k] L.V) = _
      rw [TensorProduct.tmul_smul]
      exact map_smul μ[L].1 _ _)

/-- The algebra that underlies an algebra with an action of `H`. -/
@[implicit_reducible]
def Carrier : Type u := L.V

instance : Ring (Carrier L) := monRing L

instance : Algebra k (Carrier L) := monAlgebra L

end Mon

variable [HopfAlgebra k H] [BraidedCategory (FDRep k H)] {F : CoendAlgebra (FDRep k H)}
  {L : FDRep k H} [MonObj L]

/-- The matrix on `V` of a map of the coend algebra into an algebra, in a basis of `V`. -/
def entries (j : F.X ⟶ L) (V : FDRep k H) {i : Type*} (b : Module.Basis i k V.V) :
    Matrix i i (Carrier L) :=
  Matrix.of fun p q => (F.ι V ≫ j).1 (b.coord p ⊗ₜ[k] b q : Module.Dual k V.V ⊗[k] V.V)

omit [BraidedCategory (FDRep k H)] in
/-- The coevaluation of the matrix units, in a basis. -/
theorem coev_apply (V : FDRep k H) {i : Type*} [Fintype i] (b : Module.Basis i k V.V) (v : V.V) :
    (FurtherNotions.ModuliAlgebra.coev V).1 v =
      ∑ p, b p ⊗ₜ[k] (b.coord p ⊗ₜ[k] v : Module.Dual k V.V ⊗[k] V.V) := by
  have h : _root_.coevaluation k V.V 1 = ∑ p, b p ⊗ₜ[k] b.coord p := by
    apply ((TensorProduct.comm k _ _).trans (dualTensorHomEquiv k V.V V.V)).injective
    rw [coevaluation_apply_one]
    ext v
    have h := (Module.Basis.ofVectorSpace k V.V).sum_repr v
    simpa [dualTensorHomEquiv, b.sum_repr] using h
  have e : (FurtherNotions.ModuliAlgebra.coev V).1 v = TensorProduct.assoc k V.V (Module.Dual k V.V) V.V
      (_root_.coevaluation k V.V 1 ⊗ₜ[k] v) := rfl
  rw [e, h, TensorProduct.sum_tmul, map_sum]
  rfl

/-- The operator of the coaction is the multiplication by the matrix. -/
theorem hasMatrix_operator (j : F.X ⟶ L) (V : FDRep k H) {i : Type*} [Fintype i]
    (b : Module.Basis i k V.V) :
    HasMatrix (L := Carrier L) b b
      (FurtherNotions.ModuliAlgebra.operator (FurtherNotions.ModuliAlgebra.coact F V) j).1
        (entries j V b) := fun p x => by
  rw [FurtherNotions.ModuliAlgebra.operator_coact]
  have e : (FurtherNotions.ModuliAlgebra.operator (FurtherNotions.ModuliAlgebra.coev V) (F.ι V ≫ j)).1
      (b p ⊗ₜ[k] x : V.V ⊗[k] L.V) = (V ◁ ((F.ι V ≫ j) ▷ L ≫ μ)).1 (TensorProduct.assoc k V.V
        (Module.Dual k V.V ⊗[k] V.V) L.V ((FurtherNotions.ModuliAlgebra.coev V).1 (b p) ⊗ₜ[k] x)) := rfl
  refine e.trans ?_
  rw [coev_apply V b, TensorProduct.sum_tmul, map_sum, map_sum]
  rfl

section Relations

variable {R : H ⊗[k] H}

omit [BraidedCategory (FDRep k H)] in
/-- The flip exchanges the two factors of a two-tensor. -/
theorem tensorAction_comm (V W : FDRep k H) (u : H ⊗[k] H) :
    FDRep.tensorAction V W (TensorProduct.comm k H H u) ∘ₗ (TensorProduct.comm k W.V V.V).toLinearMap
      = (TensorProduct.comm k W.V V.V).toLinearMap ∘ₗ FDRep.tensorAction W V u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    refine TensorProduct.ext' fun w v => ?_
    simp [FDRep.tensorAction, Module.endTensorEndAlgHom_apply]
  | add s t hs ht => simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hs, ht]

variable (hR : IsUnit R) (hβ : ∀ V W : FDRep k H, (β_ V W).hom.1 =
  (TensorProduct.comm k V.V W.V).toLinearMap ∘ₗ FDRep.tensorAction V W R)

include hR hβ in
/-- The inverse braiding is the flip followed by the inverse of the R-matrix. -/
theorem braiding_inv_val (V W : FDRep k H) : (β_ V W).inv.1 =
    FDRep.tensorAction V W (Ring.inverse R) ∘ₗ (TensorProduct.comm k W.V V.V).toLinearMap := by
  have h : (β_ V W).inv.1 ∘ₗ (β_ V W).hom.1 = LinearMap.id :=
    congrArg Subtype.val (β_ V W).hom_inv_id
  have h1 : FDRep.tensorAction V W R ∘ₗ FDRep.tensorAction V W (Ring.inverse R) = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← map_mul, Ring.mul_inverse_cancel _ hR, map_one]
    rfl
  have h2 : (TensorProduct.comm k V.V W.V).toLinearMap ∘ₗ
      (TensorProduct.comm k W.V V.V).toLinearMap = LinearMap.id := by
    ext
    simp
  calc (β_ V W).inv.1
      = (β_ V W).inv.1 ∘ₗ (TensorProduct.comm k V.V W.V).toLinearMap ∘ₗ
          (FDRep.tensorAction V W R ∘ₗ FDRep.tensorAction V W (Ring.inverse R)) ∘ₗ
            (TensorProduct.comm k W.V V.V).toLinearMap := by
        rw [h1, LinearMap.id_comp, h2, LinearMap.comp_id]
    _ = _ := by
        rw [hβ] at h
        simp only [← LinearMap.comp_assoc] at h ⊢
        rw [h, LinearMap.id_comp]

variable (V W : FDRep k H) {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
  (b : Module.Basis i k V.V) (c : Module.Basis j k W.V)

variable (L) in
/-- The matrix of a two-tensor on `V ⊗ W`, with entries in `L`. -/
def tensorEntries (u : H ⊗[k] H) : Matrix (i × j) (i × j) (Carrier L) :=
  endMatrix (Carrier L) b c (FDRep.tensorAction V W u)

variable {f e : F.X ⟶ L}

include hR hβ in
/-- **The exchange of two loops that are not linked.** -/
theorem exchange_braiding (h : (f ⊗ₘ e) ≫ μ = (β_ F.X F.X).hom ≫ (e ⊗ₘ f) ≫ μ) :
    (entries f V b ⊗ₖ 1) * tensorEntries L V W b c R * (1 ⊗ₖ entries e W c) =
      tensorEntries L V W b c R * (1 ⊗ₖ entries e W c) * tensorEntries L V W b c (Ring.inverse R) *
        (entries f V b ⊗ₖ 1) * tensorEntries L V W b c R := by
  refine exchange_of_operator (hasMatrix_operator f V b) (hasMatrix_operator e W c) ?_
  rw [← hβ, ← braiding_inv_val hR hβ]
  exact congrArg Subtype.val (FurtherNotions.ModuliAlgebra.operator_exchange_braiding h V W)

include hβ in
/-- **The exchange of two linked loops.** -/
theorem exchange_linked [∀ X : FDRep k H, (tensorLeft X).IsLeftAdjoint]
    (h : (f ⊗ₘ e) ≫ μ = F.linkedCrossing.hom ≫ (e ⊗ₘ f) ≫ μ) :
    (entries f V b ⊗ₖ 1) * tensorEntries L V W b c R * (1 ⊗ₖ entries e W c) =
      tensorEntries L V W b c R * (1 ⊗ₖ entries e W c) *
        tensorEntries L V W b c (TensorProduct.comm k H H R) *
        (entries f V b ⊗ₖ 1) * tensorEntries L V W b c R := by
  refine exchange_of_operator (hasMatrix_operator f V b) (hasMatrix_operator e W c) ?_
  rw [← hβ, tensorAction_comm, ← hβ]
  exact congrArg Subtype.val (FurtherNotions.ModuliAlgebra.operator_exchange_linked h V W)

include hβ in
/-- **Fusion** of the matrices of a map of algebras. -/
theorem fusion (h : (f ⊗ₘ f) ≫ μ = F.mul ≫ f) :
    (entries f V b ⊗ₖ 1) * tensorEntries L V W b c R * (1 ⊗ₖ entries f W c) =
      tensorEntries L V W b c R * entries f (V ⊗ W) (b.tensorProduct c) := by
  refine fusion_of_operator (hasMatrix_operator f V b) (hasMatrix_operator f W c)
    (hasMatrix_operator f (V ⊗ W) (b.tensorProduct c)) ?_
  rw [← hβ]
  have h' := congrArg Subtype.val (FurtherNotions.ModuliAlgebra.operator_fusion h V W)
  rw [FurtherNotions.ModuliAlgebra.coact_congr (V ⊗ W) hasRightDualTensor inferInstance] at h'
  exact h'

omit [DecidableEq i] [DecidableEq j] [Fintype i] [Fintype j] in
/-- The operators of the coaction are natural. -/
theorem operator_naturality {V W : FDRep k H} (u : V ⟶ W) :
    FurtherNotions.ModuliAlgebra.operator (FurtherNotions.ModuliAlgebra.coact F V) f ≫ u ▷ L =
      u ▷ L ≫ FurtherNotions.ModuliAlgebra.operator (FurtherNotions.ModuliAlgebra.coact F W) f := by
  simp only [FurtherNotions.ModuliAlgebra.operator, Category.assoc]
  rw [whisker_exchange, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
    FurtherNotions.ModuliAlgebra.coact_naturality, comp_whiskerRight_assoc]

omit [DecidableEq j] in
/-- The matrices are natural. -/
theorem entries_naturality {V W : FDRep k H} (u : V ⟶ W) (b : Module.Basis i k V.V)
    (c : Module.Basis j k W.V) :
    (LinearMap.toMatrix b c u.1).map (algebraMap k (Carrier L)) * entries f V b =
      entries f W c * (LinearMap.toMatrix b c u.1).map (algebraMap k (Carrier L)) := by
  refine HasMatrix.unique ((hasMatrix_rTensor u.1).comp (hasMatrix_operator f V b)) ?_
  have h' : u.1.rTensor L.V ∘ₗ _ = _ := congrArg Subtype.val (operator_naturality (f := f) u)
  exact h' ▸ (hasMatrix_operator f W c).comp (hasMatrix_rTensor u.1)

end Relations

end AGS.GraphPresentation

end
