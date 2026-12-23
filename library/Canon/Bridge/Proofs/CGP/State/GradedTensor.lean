import Canon.GradedObject.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Field.ULift
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Products of graded complex vector spaces from products of total spaces

A family of complex vector spaces indexed by the degrees is a graded module over the universe
lift of `ℂ`.  A bilinear product of total spaces which adds degrees gives, after multiplication
by a nonzero scalar for each pair of degrees, an isomorphism out of the graded tensor product.
The conditions of a monoidal functor for these isomorphisms reduce to elements.

* `CGP.GradedTransfer.exists_productIso`: the isomorphism of a product.
* `CGP.GradedTransfer.natural`, `associativity`, `left_unitality`, `right_unitality`: the
  conditions on elements.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory GradedObject.Monoidal
open scoped TensorProduct DirectSum

namespace CGP.GradedTransfer

/-- Complex vector spaces indexed by the degrees, as a graded module over the lift of `ℂ`. -/
abbrev gr (A : ℤ → Type 1) [∀ m, AddCommGroup (A m)] [∀ m, Module ℂ (A m)] :
    GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ)) :=
  fun m => ModuleCat.of (ULift.{1} ℂ) (A m)

/-- The unit of the graded tensor product in degree zero at the number one. -/
abbrev unitOne : ((𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ)))) 0 : Type 1) :=
  (tensorUnit₀ (I := ℤ) (C := ModuleCat.{1} (ULift.{1} ℂ))).inv.hom (1 : ULift.{1} ℂ)

section

variable {A B : ℤ → Type 1} [∀ m, AddCommGroup (A m)] [∀ m, Module ℂ (A m)]
  [∀ m, AddCommGroup (B m)] [∀ m, Module ℂ (B m)]

/-- The element `x ⊗ y` of the graded tensor product in the degree of its summand. -/
abbrev ι (m n j : ℤ) (h : m + n = j) (x : A m) (y : B n) :
    ((gr A ⊗ gr B : GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) j : Type 1) :=
  (ιTensorObj (gr A) (gr B) m n j h).hom (x ⊗ₜ[ULift.{1} ℂ] y)

/-- Two maps out of a graded tensor product that agree on the products are equal. -/
theorem hom_ext_ι {j : ℤ} {Z : ModuleCat.{1} (ULift.{1} ℂ)}
    {f g : (gr A ⊗ gr B : GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) j ⟶ Z}
    (h : ∀ (m n : ℤ) (hj : m + n = j) (x : A m) (y : B n),
      f.hom (ι m n j hj x y) = g.hom (ι m n j hj x y)) : f = g :=
  tensorObj_ext _ _ fun m n hj => ModuleCat.hom_ext (TensorProduct.ext' fun x y => h m n hj x y)

variable {A' B' : ℤ → Type 1} [∀ m, AddCommGroup (A' m)] [∀ m, Module ℂ (A' m)]
  [∀ m, AddCommGroup (B' m)] [∀ m, Module ℂ (B' m)]

/-- A tensor product of two morphisms on a product. -/
theorem tensorHom_ι (f : gr A ⟶ gr A') (g : gr B ⟶ gr B') (m n j : ℤ) (h : m + n = j) (x : A m)
    (y : B n) :
    ((f ⊗ₘ g) j).hom (ι m n j h x y) = ι m n j h ((f m).hom x) ((g n).hom y) :=
  congrArg (fun φ => φ.hom (x ⊗ₜ[ULift.{1} ℂ] y)) (ι_tensorHom f g m n j h)

/-- A morphism whiskered on the right on a product. -/
theorem whiskerRight_ι {X : GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))} (f : X ⟶ gr A')
    (m n j : ℤ) (h : m + n = j) (x : (X m : Type 1)) (y : B n) :
    ((f ▷ gr B) j).hom ((ιTensorObj X (gr B) m n j h).hom (x ⊗ₜ[ULift.{1} ℂ] y)) =
      ι m n j h ((f m).hom x) y :=
  congrArg (fun φ => φ.hom (x ⊗ₜ[ULift.{1} ℂ] y)) (ι_tensorHom f (𝟙 (gr B)) m n j h)

/-- A morphism whiskered on the left on a product. -/
theorem whiskerLeft_ι {X : GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))} (g : X ⟶ gr B')
    (m n j : ℤ) (h : m + n = j) (x : A m) (y : (X n : Type 1)) :
    ((gr A ◁ g) j).hom ((ιTensorObj (gr A) X m n j h).hom (x ⊗ₜ[ULift.{1} ℂ] y)) =
      ι m n j h x ((g n).hom y) :=
  congrArg (fun φ => φ.hom (x ⊗ₜ[ULift.{1} ℂ] y)) (ι_tensorHom (𝟙 (gr A)) g m n j h)

end

section Product

variable {A B C : ℤ → Type 1} [∀ m, AddCommGroup (A m)] [∀ m, Module ℂ (A m)]
  [∀ m, AddCommGroup (B m)] [∀ m, Module ℂ (B m)] [∀ m, AddCommGroup (C m)]
  [∀ m, Module ℂ (C m)]

/-- The morphism `μ` is the product `G` of total spaces multiplied, on the summand of the
degrees `m` and `n`, by `c m n`. -/
def IsProduct (c : ℤ → ℤ → ℂ) (G : (⨁ m, A m) →ₗ[ℂ] (⨁ n, B n) →ₗ[ℂ] ⨁ j, C j)
    (μ : gr A ⊗ gr B ⟶ gr C) : Prop :=
  ∀ (m n j : ℤ) (h : m + n = j) (x : A m) (y : B n),
    DirectSum.lof ℂ ℤ C j ((μ j).hom (ι m n j h x y)) =
      c m n • G (DirectSum.lof ℂ ℤ A m x) (DirectSum.lof ℂ ℤ B n y)

/-- A bijective product of total spaces which adds degrees, with nonzero scalars, gives an
isomorphism out of the graded tensor product. -/
theorem exists_productIso {c : ℤ → ℤ → ℂ} (hc : ∀ m n, c m n ≠ 0)
    (G : (⨁ m, A m) →ₗ[ℂ] (⨁ n, B n) →ₗ[ℂ] ⨁ j, C j)
    (hG : ∀ (m n : ℤ) (x : A m) (y : B n),
      ∃ z, G (DirectSum.lof ℂ ℤ A m x) (DirectSum.lof ℂ ℤ B n y) = DirectSum.lof ℂ ℤ C (m + n) z)
    (hb : Function.Bijective (TensorProduct.lift G)) :
    ∃ μ : gr A ⊗ gr B ≅ gr C, IsProduct c G μ.hom := by
  classical
  let p : ∀ m n j : ℤ, A m →ₗ[ℂ] B n →ₗ[ℂ] C j := fun m n j =>
    c m n • (G.compl₁₂ (DirectSum.lof ℂ ℤ A m) (DirectSum.lof ℂ ℤ B n)).compr₂
      (DirectSum.component ℂ ℤ C j)
  have hp : ∀ (m n j : ℤ), m + n = j → ∀ (x : A m) (y : B n),
      DirectSum.lof ℂ ℤ C j (p m n j x y) =
        c m n • G (DirectSum.lof ℂ ℤ A m x) (DirectSum.lof ℂ ℤ B n y) := by
    rintro m n j rfl x y
    obtain ⟨z, hz⟩ := hG m n x y
    simp only [p, LinearMap.smul_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, map_smul]
    rw [hz, DirectSum.component.lof_self]
  let pU : ∀ m n j : ℤ, A m ⊗[ULift.{1} ℂ] B n →ₗ[ULift.{1} ℂ] C j := fun m n j =>
    TensorProduct.lift (LinearMap.mk₂ (ULift.{1} ℂ) (fun x y => p m n j x y)
      (fun x x' y => LinearMap.map_add₂ (p m n j) x x' y)
      (fun a x y => LinearMap.map_smul₂ (p m n j) a.down x y)
      (fun x y y' => map_add (p m n j x) y y') fun a x y => map_smul (p m n j x) a.down y)
  let μ : gr A ⊗ gr B ⟶ gr C := fun j => tensorObjDesc fun m n _ => ModuleCat.ofHom (pU m n j)
  have hμp : ∀ (m n j : ℤ) (h : m + n = j) (x : A m) (y : B n),
      (μ j).hom (ι m n j h x y) = p m n j x y := fun m n j h x y =>
    congrArg (fun φ => φ.hom (x ⊗ₜ[ULift.{1} ℂ] y))
      (ι_tensorObjDesc (X₁ := gr A) (X₂ := gr B) (A := gr C j)
        (fun m n _ => ModuleCat.ofHom (pU m n j)) m n h)
  have hμ : IsProduct c G μ := fun m n j h x y => by rw [hμp, hp m n j h]
  suffices hbij : ∀ j, Function.Bijective (μ j).hom from
    ⟨GradedObject.isoMk (gr A ⊗ gr B : GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) (gr C)
      fun j => (LinearEquiv.ofBijective (μ j).hom (hbij j)).toModuleIso, hμ⟩
  intro j
  let T := (gr A ⊗ gr B : GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) j
  let : Module ℂ T := Module.compHom T (ULift.ringEquiv.symm : ℂ ≃+* ULift.{1} ℂ).toRingHom
  let μℂ : T →ₗ[ℂ] C j :=
    { toFun := (μ j).hom, map_add' := map_add _,
      map_smul' := fun a t => (μ j).hom.map_smul (ULift.up a) t }
  let ιℂ : ∀ m n, m + n = j → (A m →ₗ[ℂ] B n →ₗ[ℂ] T) := fun m n h =>
    LinearMap.mk₂ ℂ (fun x y => ι m n j h x y)
      (fun x x' y => by simp [ι, TensorProduct.add_tmul])
      (fun a x y => (congrArg (ιTensorObj (gr A) (gr B) m n j h).hom
        (TensorProduct.smul_tmul' (ULift.up.{1} a) x y).symm).trans
          ((ιTensorObj (gr A) (gr B) m n j h).hom.map_smul _ _))
      (fun x y y' => by simp [ι, TensorProduct.tmul_add])
      (fun a x y => (congrArg (ιTensorObj (gr A) (gr B) m n j h).hom
        (TensorProduct.tmul_smul (ULift.up.{1} a) x y)).trans
          ((ιTensorObj (gr A) (gr B) m n j h).hom.map_smul _ _))
  let D : ∀ m n, A m →ₗ[ℂ] B n →ₗ[ℂ] T := fun m n =>
    if h : m + n = j then (c m n)⁻¹ • ιℂ m n h else 0
  let Φ : (⨁ m, A m) ⊗[ℂ] (⨁ n, B n) →ₗ[ℂ] T := TensorProduct.lift
    (DirectSum.toModule ℂ ℤ _ fun m =>
      LinearMap.flip (DirectSum.toModule ℂ ℤ _ fun n => LinearMap.flip (D m n)))
  have hΦ : ∀ m n x y,
      Φ (DirectSum.lof ℂ ℤ A m x ⊗ₜ[ℂ] DirectSum.lof ℂ ℤ B n y) = D m n x y := fun m n x y => by
    simp [Φ]
  have key : μℂ.comp Φ = (DirectSum.component ℂ ℤ C j).comp (TensorProduct.lift G) := by
    refine TensorProduct.ext (DirectSum.linearMap_ext _ fun m => LinearMap.ext fun x =>
      DirectSum.linearMap_ext _ fun n => LinearMap.ext fun y => ?_)
    show μℂ (Φ (DirectSum.lof ℂ ℤ A m x ⊗ₜ[ℂ] DirectSum.lof ℂ ℤ B n y)) =
      DirectSum.component ℂ ℤ C j
      (TensorProduct.lift G (DirectSum.lof ℂ ℤ A m x ⊗ₜ[ℂ] DirectSum.lof ℂ ℤ B n y))
    rw [hΦ, TensorProduct.lift.tmul]
    by_cases h : m + n = j
    · simp only [D, dif_pos h, LinearMap.smul_apply, map_smul]
      show (c m n)⁻¹ • (μ j).hom (ι m n j h x y) = _
      have := congrArg (DirectSum.component ℂ ℤ C j) (hμ m n j h x y)
      rw [DirectSum.component.lof_self, map_smul] at this
      rw [this, inv_smul_smul₀ (hc m n)]
    · obtain ⟨z, hz⟩ := hG m n x y
      simp only [D, dif_neg h, LinearMap.zero_apply, map_zero]
      rw [hz, DirectSum.component.of, dif_neg h]
  let e := LinearEquiv.ofBijective (TensorProduct.lift G) hb
  let inv : C j →ₗ[ℂ] T := Φ.comp (e.symm.toLinearMap.comp (DirectSum.lof ℂ ℤ C j))
  let invU : C j →ₗ[ULift.{1} ℂ] T :=
    { toFun := inv, map_add' := map_add inv, map_smul' := fun a z => map_smul inv a.down z }
  have hl : ModuleCat.ofHom ((invU.comp (μ j).hom)) = 𝟙 T := hom_ext_ι fun m n h x y => by
    show inv ((μ j).hom (ι m n j h x y)) = ι m n j h x y
    have e₁ : e.symm (DirectSum.lof ℂ ℤ C j ((μ j).hom (ι m n j h x y))) =
        c m n • (DirectSum.lof ℂ ℤ A m x ⊗ₜ[ℂ] DirectSum.lof ℂ ℤ B n y) := by
      rw [LinearEquiv.symm_apply_eq, hμ, map_smul]
      exact congrArg _ (TensorProduct.lift.tmul (f' := G) _ _).symm
    show Φ (e.symm _) = _
    rw [e₁, map_smul, hΦ]
    simp only [D, dif_pos h, LinearMap.smul_apply]
    rw [smul_inv_smul₀ (hc m n)]
    rfl
  refine Function.bijective_iff_has_inverse.2 ⟨inv, fun t => congrArg (fun φ => φ.hom t) hl,
    fun z => ?_⟩
  exact (LinearMap.congr_fun key _).trans
    ((congrArg (DirectSum.component ℂ ℤ C j) (e.apply_symm_apply _)).trans
      (DirectSum.component.lof_self ℂ j z))

variable {A' B' C' : ℤ → Type 1} [∀ m, AddCommGroup (A' m)] [∀ m, Module ℂ (A' m)]
  [∀ m, AddCommGroup (B' m)] [∀ m, Module ℂ (B' m)] [∀ m, AddCommGroup (C' m)]
  [∀ m, Module ℂ (C' m)]

/-- The morphism `f` of graded spaces is the linear map `F` of total spaces. -/
def IsTotal (F : (⨁ m, A m) →ₗ[ℂ] ⨁ m, A' m) (f : gr A ⟶ gr A') : Prop :=
  ∀ m x, DirectSum.lof ℂ ℤ A' m ((f m).hom x) = F (DirectSum.lof ℂ ℤ A m x)

/-- Two morphisms with one total map are equal. -/
theorem IsTotal.unique {F : (⨁ m, A m) →ₗ[ℂ] ⨁ m, A' m} {f g : gr A ⟶ gr A'} (hf : IsTotal F f)
    (hg : IsTotal F g) : f = g :=
  funext fun m => ModuleCat.hom_ext (LinearMap.ext fun x =>
    DirectSum.of_injective m ((hf m x).trans (hg m x).symm))

/-- Products commute with morphisms whose total maps commute with the products of totals. -/
theorem natural {c : ℤ → ℤ → ℂ} {G : (⨁ m, A m) →ₗ[ℂ] (⨁ n, B n) →ₗ[ℂ] ⨁ j, C j}
    {G' : (⨁ m, A' m) →ₗ[ℂ] (⨁ n, B' n) →ₗ[ℂ] ⨁ j, C' j} {μ : gr A ⊗ gr B ⟶ gr C}
    {μ' : gr A' ⊗ gr B' ⟶ gr C'} (hμ : IsProduct c G μ) (hμ' : IsProduct c G' μ')
    {F₁ : (⨁ m, A m) →ₗ[ℂ] ⨁ m, A' m} {F₂ : (⨁ m, B m) →ₗ[ℂ] ⨁ m, B' m}
    {F : (⨁ m, C m) →ₗ[ℂ] ⨁ m, C' m} {f₁ : gr A ⟶ gr A'} {f₂ : gr B ⟶ gr B'}
    {f : gr C ⟶ gr C'} (h₁ : IsTotal F₁ f₁) (h₂ : IsTotal F₂ f₂) (h : IsTotal F f)
    (hF : ∀ x y, G' (F₁ x) (F₂ y) = F (G x y)) : (f₁ ⊗ₘ f₂) ≫ μ' = μ ≫ f := by
  funext j
  refine hom_ext_ι fun m n hj x y => ?_
  show (μ' j).hom (((f₁ ⊗ₘ f₂) j).hom (ι m n j hj x y)) = (f j).hom ((μ j).hom (ι m n j hj x y))
  rw [tensorHom_ι]
  refine DirectSum.of_injective (β := C') j ?_
  show DirectSum.lof ℂ ℤ C' j _ = DirectSum.lof ℂ ℤ C' j _
  rw [hμ', h₁, h₂, hF, h, hμ, map_smul]

variable {D P Q R : ℤ → Type 1} [∀ m, AddCommGroup (D m)] [∀ m, Module ℂ (D m)]
  [∀ m, AddCommGroup (P m)] [∀ m, Module ℂ (P m)] [∀ m, AddCommGroup (Q m)] [∀ m, Module ℂ (Q m)]
  [∀ m, AddCommGroup (R m)] [∀ m, Module ℂ (R m)]

/-- Products are associative when the products of totals are and the scalars form a cocycle. -/
theorem associativity {c : ℤ → ℤ → ℂ}
    (hc : ∀ l m n, c l m * c (l + m) n = c m n * c l (m + n))
    {G₁ : (⨁ m, A m) →ₗ[ℂ] (⨁ n, B n) →ₗ[ℂ] ⨁ j, C j}
    {G₂ : (⨁ m, C m) →ₗ[ℂ] (⨁ n, D n) →ₗ[ℂ] ⨁ j, P j}
    {G₃ : (⨁ m, B m) →ₗ[ℂ] (⨁ n, D n) →ₗ[ℂ] ⨁ j, Q j}
    {G₄ : (⨁ m, A m) →ₗ[ℂ] (⨁ n, Q n) →ₗ[ℂ] ⨁ j, R j}
    {μ₁ : gr A ⊗ gr B ⟶ gr C} {μ₂ : gr C ⊗ gr D ⟶ gr P} {μ₃ : gr B ⊗ gr D ⟶ gr Q}
    {μ₄ : gr A ⊗ gr Q ⟶ gr R} (h₁ : IsProduct c G₁ μ₁) (h₂ : IsProduct c G₂ μ₂)
    (h₃ : IsProduct c G₃ μ₃) (h₄ : IsProduct c G₄ μ₄) {K : (⨁ m, P m) →ₗ[ℂ] ⨁ m, R m}
    {k : gr P ⟶ gr R} (hk : IsTotal K k) (hG : ∀ x y z, K (G₂ (G₁ x y) z) = G₄ x (G₃ y z)) :
    μ₁ ▷ gr D ≫ μ₂ ≫ k = (α_ (gr A) (gr B) (gr D)).hom ≫ gr A ◁ μ₃ ≫ μ₄ := by
  funext j
  refine tensorObj₃'_ext _ _ fun l m n hj => ModuleCat.hom_ext (TensorProduct.ext'
    fun xy z => ?_)
  induction xy using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
  | tmul x y =>
    have e : ((α_ (gr A) (gr B) (gr D)).hom j).hom
        ((ιTensorObj (gr A ⊗ gr B) (gr D) (l + m) n j hj).hom
          (ι l m (l + m) rfl x y ⊗ₜ[ULift.{1} ℂ] z)) =
        (ιTensorObj (gr A) (gr B ⊗ gr D) l (m + n) j (by omega)).hom
          (x ⊗ₜ[ULift.{1} ℂ] ι m n (m + n) rfl y z) :=
      congrArg (fun φ => φ.hom ((x ⊗ₜ[ULift.{1} ℂ] y) ⊗ₜ[ULift.{1} ℂ] z))
        (ιTensorObj₃'_associator_hom (gr A) (gr B) (gr D) l m n j hj)
    show (k j).hom ((μ₂ j).hom (((μ₁ ▷ gr D) j).hom
        ((ιTensorObj (gr A ⊗ gr B) (gr D) (l + m) n j hj).hom
          (ι l m (l + m) rfl x y ⊗ₜ[ULift.{1} ℂ] z)))) =
      (μ₄ j).hom (((gr A ◁ μ₃) j).hom (((α_ (gr A) (gr B) (gr D)).hom j).hom
        ((ιTensorObj (gr A ⊗ gr B) (gr D) (l + m) n j hj).hom
          (ι l m (l + m) rfl x y ⊗ₜ[ULift.{1} ℂ] z))))
    rw [e, whiskerRight_ι, whiskerLeft_ι]
    refine DirectSum.of_injective (β := R) j ?_
    show DirectSum.lof ℂ ℤ R j _ = DirectSum.lof ℂ ℤ R j _
    rw [hk, h₂, h₄, h₁, h₃]
    simp only [map_smul, LinearMap.smul_apply, smul_smul, hG]
    rw [mul_comm (c l (m + n)) (c m n), ← hc, mul_comm]

/-- An element of degree zero that spans the total space freely gives an isomorphism from the
unit. -/
theorem exists_unitIso (u : C 0)
    (hb : Function.Bijective fun t : ℂ => t • DirectSum.lof ℂ ℤ C 0 u) :
    ∃ ε : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ≅ gr C,
      (tensorUnit₀.inv ≫ ε.hom 0).hom (1 : ULift.{1} ℂ) = u := by
  classical
  have hs : ∀ j : ℤ, j ≠ 0 → Subsingleton (C j) := fun j hj => by
    refine ⟨fun x y => ?_⟩
    obtain ⟨s, hs⟩ := hb.2 (DirectSum.lof ℂ ℤ C j (x - y))
    have := congrArg (DirectSum.component ℂ ℤ C j) hs
    rw [map_smul, DirectSum.component.of, dif_neg (Ne.symm hj), smul_zero,
      DirectSum.component.lof_self] at this
    exact sub_eq_zero.1 this.symm
  have hu : Function.Bijective (LinearMap.toSpanSingleton (ULift.{1} ℂ) (C 0) u) := by
    refine ⟨fun s t h => ULift.ext _ _ (hb.1 ?_), fun x => ?_⟩
    · have h' := congrArg (DirectSum.lof ℂ ℤ C 0) (show s.down • u = t.down • u from h)
      rwa [map_smul, map_smul] at h'
    · obtain ⟨t, ht⟩ := hb.2 (DirectSum.lof ℂ ℤ C 0 x)
      exact ⟨ULift.up t, DirectSum.of_injective (β := C) 0
        ((map_smul (DirectSum.lof ℂ ℤ C 0) t u).trans ht)⟩
  let e₀ : (𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ)))) 0 ≅ gr C 0 :=
    tensorUnit₀ ≪≫ (LinearEquiv.ofBijective _ hu).toModuleIso
  let e : ∀ j, (𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ)))) j ≅ gr C j := fun j =>
    if h : j = 0 then eqToIso (congrArg _ h) ≪≫ e₀ ≪≫ eqToIso (congrArg _ h.symm)
    else (isInitialTensorUnitApply j h).uniqueUpToIso
      (@ModuleCat.isZero_of_subsingleton _ _ (gr C j) (hs j h)).isInitial
  refine ⟨GradedObject.isoMk _ _ e, ?_⟩
  show (tensorUnit₀.inv ≫ (e 0).hom).hom (1 : ULift.{1} ℂ) = u
  simp only [e, dif_pos, eqToIso_refl, Iso.refl_trans, Iso.trans_refl, e₀, Iso.trans_hom,
    Iso.inv_hom_id_assoc]
  exact one_smul _ u

/-- A graded space with a finite dimensional total space is finite dimensional. -/
theorem isFiniteDimensional_gr (h : Module.Finite ℂ (⨁ m, A m)) :
    GradedObject.isFiniteDimensional ℤ (ULift.{1} ℂ) (gr A) := by
  obtain ⟨s, hs⟩ := h.fg_top
  refine ⟨⟨s, eq_top_iff.2 fun x _ => ?_⟩⟩
  induction (hs ▸ Submodule.mem_top : x ∈ Submodule.span ℂ (s : Set (⨁ m, A m)))
    using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact zero_mem _
  | add z w _ _ hz hw => exact add_mem (hz trivial) (hw trivial)
  | smul a z _ hz => exact Submodule.smul_mem _ (ULift.up.{1} a) (hz trivial)

/-- The span of the products of two subspaces is the subspace spanned by their products in the
total space. -/
theorem span_product_eq {c : ℤ → ℤ → ℂ} (hc : ∀ m n, c m n ≠ 0)
    {G : (⨁ m, A m) →ₗ[ℂ] (⨁ n, B n) →ₗ[ℂ] ⨁ j, C j} {μ : gr A ⊗ gr B ⟶ gr C}
    (hμ : IsProduct c G μ) {m n j : ℤ} (h : m + n = j) (K : Submodule ℂ (A m))
    (L : Submodule ℂ (B n)) (M : Submodule ℂ (C j))
    (hM : Submodule.span ℂ {z | ∃ x ∈ K, ∃ y ∈ L,
      G (DirectSum.lof ℂ ℤ A m x) (DirectSum.lof ℂ ℤ B n y) = z} =
        M.map (DirectSum.lof ℂ ℤ C j)) :
    Submodule.span ℂ {z | ∃ x ∈ K, ∃ y ∈ L, (μ j).hom (ι m n j h x y) = z} = M := by
  refine Submodule.map_injective_of_injective (f := DirectSum.lof ℂ ℤ C j)
    (DirectSum.of_injective j) ?_
  rw [← hM, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    rw [hμ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, y, hy, rfl⟩)
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [← inv_smul_smul₀ (hc m n) (G _ _), ← hμ m n j h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩)

variable {U : ℤ → Type 1} [∀ m, AddCommGroup (U m)] [∀ m, Module ℂ (U m)]

/-- The left unit condition on elements. -/
theorem left_unitality {c : ℤ → ℤ → ℂ} {γ : ℂ} (hc : ∀ n, c 0 n = γ)
    {G : (⨁ m, U m) →ₗ[ℂ] (⨁ n, B n) →ₗ[ℂ] ⨁ j, C j} {μ : gr U ⊗ gr B ⟶ gr C}
    (hμ : IsProduct c G μ) {ε : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ⟶ gr U} {u : U 0}
    (hε : (tensorUnit₀.inv ≫ ε 0).hom (1 : ULift.{1} ℂ) = u)
    {K : (⨁ m, C m) →ₗ[ℂ] ⨁ m, B m} {k : gr C ⟶ gr B} (hk : IsTotal K k)
    (hG : ∀ y, γ • K (G (DirectSum.lof ℂ ℤ U 0 u) y) = y) :
    (λ_ (gr B)).hom = ε ▷ gr B ≫ μ ≫ k := by
  suffices key : (λ_ (gr B)).inv ≫ ε ▷ gr B ≫ μ ≫ k = 𝟙 (gr B) from
    (((Iso.inv_comp_eq (λ_ (gr B))).1 key).trans (Category.comp_id _)).symm
  refine funext fun j => ModuleCat.hom_ext (LinearMap.ext fun (y : B j) => ?_)
  show (k j).hom ((μ j).hom (((ε ▷ gr B) j).hom
    ((ιTensorObj (𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ)))) (gr B) 0 j j (zero_add j)).hom
      (unitOne ⊗ₜ[ULift.{1} ℂ] y)))) = y
  rw [whiskerRight_ι, show (ε 0).hom (unitOne) = u from hε]
  refine DirectSum.of_injective (β := B) j ?_
  show DirectSum.lof ℂ ℤ B j _ = DirectSum.lof ℂ ℤ B j _
  rw [hk, hμ, hc, map_smul, hG]

/-- The right unit condition on elements. -/
theorem right_unitality {c : ℤ → ℤ → ℂ} {γ : ℂ} (hc : ∀ n, c n 0 = γ)
    {G : (⨁ m, B m) →ₗ[ℂ] (⨁ n, U n) →ₗ[ℂ] ⨁ j, C j} {μ : gr B ⊗ gr U ⟶ gr C}
    (hμ : IsProduct c G μ) {ε : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ⟶ gr U} {u : U 0}
    (hε : (tensorUnit₀.inv ≫ ε 0).hom (1 : ULift.{1} ℂ) = u)
    {K : (⨁ m, C m) →ₗ[ℂ] ⨁ m, B m} {k : gr C ⟶ gr B} (hk : IsTotal K k)
    (hG : ∀ y, γ • K (G y (DirectSum.lof ℂ ℤ U 0 u)) = y) :
    (ρ_ (gr B)).hom = gr B ◁ ε ≫ μ ≫ k := by
  suffices key : (ρ_ (gr B)).inv ≫ gr B ◁ ε ≫ μ ≫ k = 𝟙 (gr B) from
    (((Iso.inv_comp_eq (ρ_ (gr B))).1 key).trans (Category.comp_id _)).symm
  refine funext fun j => ModuleCat.hom_ext (LinearMap.ext fun (y : B j) => ?_)
  show (k j).hom ((μ j).hom (((gr B ◁ ε) j).hom
    ((ιTensorObj (gr B) (𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ)))) j 0 j (add_zero j)).hom
      (y ⊗ₜ[ULift.{1} ℂ] unitOne)))) = y
  rw [whiskerLeft_ι, show (ε 0).hom (unitOne) = u from hε]
  refine DirectSum.of_injective (β := B) j ?_
  show DirectSum.lof ℂ ℤ B j _ = DirectSum.lof ℂ ℤ B j _
  rw [hk, hμ, hc, map_smul, hG]

end Product

end CGP.GradedTransfer

end
