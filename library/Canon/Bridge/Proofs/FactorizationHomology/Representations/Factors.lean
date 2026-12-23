/-
Representations of a product of two group functors.
-/
import Canon.Other.Proofs.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepPresentable

/-!
# Representations of a product of two group functors

Let `α : G ⟶ G₁` and `β : G ⟶ G₂` make every group of points of `G` the product of those of `G₁`
and `G₂`. Then the two factors map into `G`, every point is a product of one from each, and a
linear map commutes with `G` as soon as it commutes with both factors. The external product of
representations is cocontinuous and linear in each variable.
-/

universe u

open CategoryTheory Limits MonoidalCategory TensorProduct
open TensorProduct.AlgebraTensorModule (distribBaseChange)

noncomputable section

namespace FactorizationHomology.Bridge

open Canon

variable {k : Type u} [Field k] {G G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- Two maps of group functors make the source the product of their targets on points. -/
abbrev IsPointsProduct (α : G ⟶ G₁) (β : G ⟶ G₂) : Prop :=
  ∀ R, Function.Bijective fun g : G.obj R ↦ (α.app R g, β.app R g)

variable {α : G ⟶ G₁} {β : G ⟶ G₂}

namespace IsPointsProduct

variable (h : IsPointsProduct α β)

include h in
theorem ext {R : CommAlgCat.{u} k} {g g' : G.obj R} (hα : α.app R g = α.app R g')
    (hβ : β.app R g = β.app R g') : g = g' :=
  (h R).1 (Prod.ext hα hβ)

/-- The point with the given components. -/
def pair (R : CommAlgCat.{u} k) (g₁ : G₁.obj R) (g₂ : G₂.obj R) : G.obj R :=
  ((h R).2 (g₁, g₂)).choose

@[simp]
theorem fst_pair (R : CommAlgCat.{u} k) (g₁ : G₁.obj R) (g₂ : G₂.obj R) :
    α.app R (h.pair R g₁ g₂) = g₁ :=
  congrArg Prod.fst ((h R).2 (g₁, g₂)).choose_spec

@[simp]
theorem snd_pair (R : CommAlgCat.{u} k) (g₁ : G₁.obj R) (g₂ : G₂.obj R) :
    β.app R (h.pair R g₁ g₂) = g₂ :=
  congrArg Prod.snd ((h R).2 (g₁, g₂)).choose_spec

/-- The first factor, inside the product. -/
def left : G₁ ⟶ G where
  app R := GrpCat.ofHom (MonoidHom.mk' (fun g ↦ h.pair R g 1) fun g g' ↦
    h.ext (by simp) (by simp))
  naturality R S f := GrpCat.hom_ext <| MonoidHom.ext fun g ↦ by
    have hα : ∀ x, α.app S (G.map f x) = G₁.map f (α.app R x) :=
      ConcreteCategory.congr_hom (α.naturality f)
    have hβ : ∀ x, β.app S (G.map f x) = G₂.map f (β.app R x) :=
      ConcreteCategory.congr_hom (β.naturality f)
    show h.pair S (G₁.map f g) 1 = G.map f (h.pair R g 1)
    exact h.ext (by simp [hα]) (by simp [hβ])

/-- The second factor, inside the product. -/
def right : G₂ ⟶ G where
  app R := GrpCat.ofHom (MonoidHom.mk' (fun g ↦ h.pair R 1 g) fun g g' ↦
    h.ext (by simp) (by simp))
  naturality R S f := GrpCat.hom_ext <| MonoidHom.ext fun g ↦ by
    have hα : ∀ x, α.app S (G.map f x) = G₁.map f (α.app R x) :=
      ConcreteCategory.congr_hom (α.naturality f)
    have hβ : ∀ x, β.app S (G.map f x) = G₂.map f (β.app R x) :=
      ConcreteCategory.congr_hom (β.naturality f)
    show h.pair S 1 (G₂.map f g) = G.map f (h.pair R 1 g)
    exact h.ext (by simp [hα]) (by simp [hβ])

@[simp]
theorem fst_left (R : CommAlgCat.{u} k) (g : G₁.obj R) : α.app R (h.left.app R g) = g :=
  h.fst_pair R g 1

@[simp]
theorem snd_left (R : CommAlgCat.{u} k) (g : G₁.obj R) : β.app R (h.left.app R g) = 1 :=
  h.snd_pair R g 1

@[simp]
theorem fst_right (R : CommAlgCat.{u} k) (g : G₂.obj R) : α.app R (h.right.app R g) = 1 :=
  h.fst_pair R 1 g

@[simp]
theorem snd_right (R : CommAlgCat.{u} k) (g : G₂.obj R) : β.app R (h.right.app R g) = g :=
  h.snd_pair R 1 g

theorem left_mul_right (R : CommAlgCat.{u} k) (g : G.obj R) :
    h.left.app R (α.app R g) * h.right.app R (β.app R g) = g :=
  h.ext (by simp) (by simp)

theorem left_right_comm (R : CommAlgCat.{u} k) (g₁ : G₁.obj R) (g₂ : G₂.obj R) :
    h.left.app R g₁ * h.right.app R g₂ = h.right.app R g₂ * h.left.app R g₁ :=
  h.ext (by simp) (by simp)

/-- A product of functors with universal points has one. -/
theorem exists_isUniversalPoint {U₁ U₂ : CommAlgCat.{u} k} {w₁ : G₁.obj U₁} {w₂ : G₂.obj U₂}
    (hw₁ : AlgebraicRep.IsUniversalPoint U₁ w₁) (hw₂ : AlgebraicRep.IsUniversalPoint U₂ w₂)
    (h : IsPointsProduct α β) :
    ∃ (U : CommAlgCat.{u} k) (w : G.obj U), AlgebraicRep.IsUniversalPoint U w := by
  let U : CommAlgCat.{u} k := CommAlgCat.of k (U₁ ⊗[k] U₂)
  let l : U₁ ⟶ U := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let r : U₂ ⟶ U := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  refine ⟨U, h.pair U (G₁.map l w₁) (G₂.map r w₂), fun R g ↦ ?_⟩
  obtain ⟨f₁, hf₁⟩ := hw₁ R (α.app R g)
  obtain ⟨f₂, hf₂⟩ := hw₂ R (β.app R g)
  let f : U ⟶ R :=
    CommAlgCat.ofHom (Algebra.TensorProduct.lift f₁.hom f₂.hom fun _ _ ↦ Commute.all _ _)
  have hl : l ≫ f = f₁ := CommAlgCat.hom_ext <| AlgHom.ext fun a ↦ by
    show f₁.hom a * f₂.hom 1 = f₁.hom a
    rw [map_one, mul_one]
  have hr : r ≫ f = f₂ := CommAlgCat.hom_ext <| AlgHom.ext fun a ↦ by
    show f₁.hom 1 * f₂.hom a = f₂.hom a
    rw [map_one, one_mul]
  refine ⟨f, h.ext ?_ ?_⟩
  · refine (ConcreteCategory.congr_hom (α.naturality f) _).trans ?_
    show G₁.map f (α.app U _) = _
    rw [h.fst_pair, ← ConcreteCategory.comp_apply, ← G₁.map_comp, hl, hf₁]
  · refine (ConcreteCategory.congr_hom (β.naturality f) _).trans ?_
    show G₂.map f (β.app U _) = _
    rw [h.snd_pair, ← ConcreteCategory.comp_apply, ← G₂.map_comp, hr, hf₂]

/-- A linear map which commutes with both factors commutes with their product. -/
def homOfFactors {X Y : AlgebraicRep G} (f : X.module →ₗ[k] Y.module)
    (hl : ∀ (R : CommAlgCat.{u} k) (g : G₁.obj R) (x : R ⊗[k] X.module),
      f.lTensor R (X.action R (h.left.app R g) x) = Y.action R (h.left.app R g) (f.lTensor R x))
    (hr : ∀ (R : CommAlgCat.{u} k) (g : G₂.obj R) (x : R ⊗[k] X.module),
      f.lTensor R (X.action R (h.right.app R g) x) =
        Y.action R (h.right.app R g) (f.lTensor R x)) : X ⟶ Y :=
  ⟨f, fun R g x ↦ by
    rw [← h.left_mul_right R g, map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
      hl, hr]⟩

@[simp]
theorem homOfFactors_hom {X Y : AlgebraicRep G} (f : X.module →ₗ[k] Y.module) (hl) (hr) :
    (h.homOfFactors (X := X) (Y := Y) f hl hr).hom = f :=
  rfl

end IsPointsProduct

/-- The external product of representations: `(V, W)` goes to `V ⊗ W`, where a point acts on `V`
through `α` and on `W` through `β`. -/
abbrev externalProduct (α : G ⟶ G₁) (β : G ⟶ G₂) :
    AlgebraicRep G₁ ⥤ AlgebraicRep G₂ ⥤ AlgebraicRep G :=
  AlgebraicRep.restrict α ⋙ AlgebraicRep.tensorFunctor G ⋙
    (Functor.whiskeringLeft _ _ _).obj (AlgebraicRep.restrict β)

variable (α β) in
/-- The external product is linear and cocontinuous in each variable. -/
theorem isCocontinuousBilinear_externalProduct :
    IsCocontinuousBilinear k (externalProduct α β) where
  cocontinuousLinear_left a := by
    refine ⟨⟨fun {_ _ f g} ↦ AlgebraicRep.hom_ext (TensorProduct.map_add_right _ f.hom g.hom)⟩,
      ⟨fun f r ↦ AlgebraicRep.hom_ext (TensorProduct.map_smul_right r LinearMap.id f.hom)⟩, ?_⟩
    have : PreservesColimitsOfSize.{u, u}
        (((externalProduct α β).obj a) ⋙ AlgebraicRep.forgetAction G) :=
      preservesColimits_of_natIso
        (F := AlgebraicRep.forgetAction G₂ ⋙ tensorLeft a.module)
        (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
          ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl))
    exact preservesColimits_of_reflects_of_preserves _ (AlgebraicRep.forgetAction G)
  cocontinuousLinear_right b := by
    refine ⟨⟨fun {_ _ f g} ↦ AlgebraicRep.hom_ext (TensorProduct.map_add_left f.hom g.hom _)⟩,
      ⟨fun f r ↦ AlgebraicRep.hom_ext (TensorProduct.map_smul_left r f.hom LinearMap.id)⟩, ?_⟩
    have : PreservesColimitsOfSize.{u, u} (tensorRight b.module) :=
      preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight b.module)
    have : PreservesColimitsOfSize.{u, u}
        ((externalProduct α β).flip.obj b ⋙ AlgebraicRep.forgetAction G) :=
      preservesColimits_of_natIso
        (F := AlgebraicRep.forgetAction G₁ ⋙ tensorRight b.module)
        (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
          ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl))
    exact preservesColimits_of_reflects_of_preserves _ (AlgebraicRep.forgetAction G)

section Partial

variable {a b Z : Type u} [AddCommGroup a] [Module k a] [AddCommGroup b] [Module k b]
  [AddCommGroup Z] [Module k Z] {R : CommAlgCat.{u} k}

/-- A map out of a tensor product on a product with a pure element in the first place. -/
theorem lTensor_distrib_tmul_left (φ : a ⊗[k] b →ₗ[k] Z) (r : R) (v : a) (y : R ⊗[k] b) :
    φ.lTensor R ((distribBaseChange k R a b).symm ((r ⊗ₜ[k] v) ⊗ₜ y)) =
      r • (φ ∘ₗ TensorProduct.mk k a b v).lTensor R y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [tmul_add, map_add, smul_add, hy, hy']
  | tmul s w => simp [smul_tmul']

/-- A map out of a tensor product on a product with a pure element in the second place. -/
theorem lTensor_distrib_tmul_right (φ : a ⊗[k] b →ₗ[k] Z) (x : R ⊗[k] a) (r : R) (w : b) :
    φ.lTensor R ((distribBaseChange k R a b).symm (x ⊗ₜ (r ⊗ₜ[k] w))) =
      r • (φ ∘ₗ (TensorProduct.mk k a b).flip w).lTensor R x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_tmul, map_add, smul_add, hx, hx']
  | tmul s v => simp [smul_tmul', mul_comm]

end Partial

variable (h : IsPointsProduct α β) {a : AlgebraicRep G₁} {b : AlgebraicRep G₂}
  {X : AlgebraicRep G}

/-- A linear map out of an external product is one of representations if its partial maps are
maps of representations of the two factors. -/
def homOfPartials (φ : a.module ⊗[k] b.module →ₗ[k] X.module)
    (p₁ : b.module → (a ⟶ (AlgebraicRep.restrict h.left).obj X))
    (hp₁ : ∀ w, (p₁ w).hom = φ ∘ₗ (TensorProduct.mk k a.module b.module).flip w)
    (p₂ : a.module → (b ⟶ (AlgebraicRep.restrict h.right).obj X))
    (hp₂ : ∀ v, (p₂ v).hom = φ ∘ₗ TensorProduct.mk k a.module b.module v) :
    ((externalProduct α β).obj a).obj b ⟶ X :=
  h.homOfFactors (X := ((externalProduct α β).obj a).obj b) φ
    (fun R g z ↦ by
      have key : ∀ (x : R ⊗[k] a.module) (y : R ⊗[k] b.module),
          φ.lTensor R ((distribBaseChange k R a.module b.module).symm (a.action R g x ⊗ₜ y)) =
            X.action R (h.left.app R g)
              (φ.lTensor R ((distribBaseChange k R a.module b.module).symm (x ⊗ₜ y))) := by
        intro x y
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
        | tmul r w =>
          have hc := (p₁ w).comm R g x
          rw [hp₁] at hc
          rw [lTensor_distrib_tmul_right, lTensor_distrib_tmul_right]
          exact (congrArg (r • ·) hc).trans ((X.action R (h.left.app R g)).map_smul r _).symm
      refine AlgebraicRep.tensor_comm_of_tmul (V := (AlgebraicRep.restrict α).obj a)
        (W := (AlgebraicRep.restrict β).obj b) (h.left.app R g) φ
        (X.action R (h.left.app R g)).toLinearMap (fun x y ↦ ?_) z
      show φ.lTensor R ((distribBaseChange k R a.module b.module).symm
        (a.action R (α.app R (h.left.app R g)) x ⊗ₜ
          b.action R (β.app R (h.left.app R g)) y)) = _
      rw [h.fst_left, h.snd_left, map_one]
      exact key x y)
    (fun R g z ↦ by
      have key : ∀ (x : R ⊗[k] a.module) (y : R ⊗[k] b.module),
          φ.lTensor R ((distribBaseChange k R a.module b.module).symm (x ⊗ₜ b.action R g y)) =
            X.action R (h.right.app R g)
              (φ.lTensor R ((distribBaseChange k R a.module b.module).symm (x ⊗ₜ y))) := by
        intro x y
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx']
        | tmul r v =>
          have hc := (p₂ v).comm R g y
          rw [hp₂] at hc
          rw [lTensor_distrib_tmul_left, lTensor_distrib_tmul_left]
          exact (congrArg (r • ·) hc).trans ((X.action R (h.right.app R g)).map_smul r _).symm
      refine AlgebraicRep.tensor_comm_of_tmul (V := (AlgebraicRep.restrict α).obj a)
        (W := (AlgebraicRep.restrict β).obj b) (h.right.app R g) φ
        (X.action R (h.right.app R g)).toLinearMap (fun x y ↦ ?_) z
      show φ.lTensor R ((distribBaseChange k R a.module b.module).symm
        (a.action R (α.app R (h.right.app R g)) x ⊗ₜ
          b.action R (β.app R (h.right.app R g)) y)) = _
      rw [h.fst_right, h.snd_right, map_one]
      exact key x y)

/-- A vector of the second factor gives a map of representations of the first factor. -/
def insertRight (w : b.module) :
    a ⟶ (AlgebraicRep.restrict h.left).obj (((externalProduct α β).obj a).obj b) :=
  ⟨(TensorProduct.mk k a.module b.module).flip w, fun R g x ↦ by
    have key : ∀ x : R ⊗[k] a.module, ((TensorProduct.mk k a.module b.module).flip w).lTensor R x =
        (distribBaseChange k R a.module b.module).symm (x ⊗ₜ ((1 : R) ⊗ₜ[k] w)) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx']
      | tmul r v => simp
    refine (key (a.action R g x)).trans ?_
    refine Eq.trans ?_ (congrArg ((((externalProduct α β).obj a).obj b).action R (h.left.app R g))
      (key x)).symm
    refine Eq.trans ?_ (AlgebraicRep.tensorAction_symm_tmul ((AlgebraicRep.restrict α).obj a)
      ((AlgebraicRep.restrict β).obj b) R (h.left.app R g) x ((1 : R) ⊗ₜ w)).symm
    show _ = (distribBaseChange k R a.module b.module).symm
      (a.action R (α.app R (h.left.app R g)) _ ⊗ₜ b.action R (β.app R (h.left.app R g)) _)
    rw [h.fst_left, h.snd_left, map_one]
    rfl⟩

/-- A vector of the first factor gives a map of representations of the second factor. -/
def insertLeft (v : a.module) :
    b ⟶ (AlgebraicRep.restrict h.right).obj (((externalProduct α β).obj a).obj b) :=
  ⟨TensorProduct.mk k a.module b.module v, fun R g y ↦ by
    have key : ∀ y : R ⊗[k] b.module, (TensorProduct.mk k a.module b.module v).lTensor R y =
        (distribBaseChange k R a.module b.module).symm (((1 : R) ⊗ₜ[k] v) ⊗ₜ y) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
      | tmul r w => simp
    refine (key (b.action R g y)).trans ?_
    refine Eq.trans ?_ (congrArg ((((externalProduct α β).obj a).obj b).action R (h.right.app R g))
      (key y)).symm
    refine Eq.trans ?_ (AlgebraicRep.tensorAction_symm_tmul ((AlgebraicRep.restrict α).obj a)
      ((AlgebraicRep.restrict β).obj b) R (h.right.app R g) ((1 : R) ⊗ₜ v) y).symm
    show _ = (distribBaseChange k R a.module b.module).symm
      (a.action R (α.app R (h.right.app R g)) _ ⊗ₜ b.action R (β.app R (h.right.app R g)) _)
    rw [h.fst_right, h.snd_right, map_one]
    rfl⟩

@[simp]
theorem insertRight_hom (w : b.module) :
    (insertRight h (a := a) w).hom = (TensorProduct.mk k a.module b.module).flip w :=
  rfl

@[simp]
theorem insertLeft_hom (v : a.module) :
    (insertLeft h (b := b) v).hom = TensorProduct.mk k a.module b.module v :=
  rfl

end FactorizationHomology.Bridge

end
