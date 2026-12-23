/-
The Day convolution of two linear presheaves on a small linear monoidal category, by generators
and relations.
-/
import Canon.Lemmas.CategoryTheory.Linear.DayConvolutionExtension
import Canon.Lemmas.CategoryTheory.Linear.YonedaTensor
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The Day convolution of linear presheaves

Let `F` and `G` be linear presheaves on a small `k`-linear monoidal category `A`. Their Day
convolution at `X` is spanned by the elements `[f, a, b]`, for `f : X ⟶ Y ⊗ Z`, `a ∈ F(Y)` and
`b ∈ G(Z)`, which are trilinear and subject to `[f ≫ (g ⊗ h), a, b] = [f, F(g) a, G(h) b]`.
The morphisms out of it are the natural bilinear families of maps `F(Y) × G(Z) → H(Y ⊗ Z)`.

## Main definitions and results

* `CategoryTheory.Linear.restr F f`: the action of a morphism of `A` on the values of a linear
  presheaf.
* `CategoryTheory.Linear.DayTensor.conv F G`, with `DayTensor.tmul`, `DayTensor.desc`,
  `DayTensor.hom_ext` and the induction principle `DayTensor.induction`.
-/

noncomputable section

universe w

namespace CategoryTheory

open Opposite MonoidalCategory
open scoped TensorProduct DirectSum

namespace Linear

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]

/-- The action of a morphism `f : X ⟶ Y` on the values of a linear presheaf. -/
def restr (F : LeftModule k A) {X Y : A} (f : X ⟶ Y) : F.obj.obj (op Y) →ₗ[k] F.obj.obj (op X) :=
  (F.obj.map f.op).hom

@[simp]
theorem restr_id (F : LeftModule k A) (X : A) (a : F.obj.obj (op X)) : restr F (𝟙 X) a = a := by
  rw [restr, op_id, CategoryTheory.Functor.map_id]
  rfl

theorem restr_restr (F : LeftModule k A) {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : F.obj.obj (op Z)) : restr F f (restr F g a) = restr F (f ≫ g) a := by
  rw [restr, restr, restr, op_comp, Functor.map_comp]
  rfl

@[simp]
theorem restr_add (F : LeftModule k A) {X Y : A} (f g : X ⟶ Y) (a : F.obj.obj (op Y)) :
    restr F (f + g) a = restr F f a + restr F g a :=
  congrArg (fun φ => φ.hom a) (LeftModule.map_add_op F f g)

@[simp]
theorem restr_smul (F : LeftModule k A) {X Y : A} (r : k) (f : X ⟶ Y) (a : F.obj.obj (op Y)) :
    restr F (r • f) a = r • restr F f a :=
  congrArg (fun φ => φ.hom a) (LeftModule.map_smul_op F r f)

/-- The component of a morphism of linear presheaves at an object, as a linear map. -/
def comp' {F G : LeftModule k A} (φ : F ⟶ G) (X : A) :
    F.obj.obj (op X) →ₗ[k] G.obj.obj (op X) :=
  (φ.hom.app (op X)).hom

theorem comp'_restr {F G : LeftModule k A} (φ : F ⟶ G) {X Y : A} (f : X ⟶ Y)
    (a : F.obj.obj (op Y)) : comp' φ X (restr F f a) = restr G f (comp' φ Y a) :=
  congrArg (fun ψ => ψ.hom a) (φ.hom.naturality f.op)

@[simp]
theorem comp'_id (F : LeftModule k A) (X : A) (a : F.obj.obj (op X)) : comp' (𝟙 F) X a = a :=
  rfl

@[simp]
theorem comp'_comp {F G H : LeftModule k A} (φ : F ⟶ G) (ψ : G ⟶ H) (X : A)
    (a : F.obj.obj (op X)) : comp' (φ ≫ ψ) X a = comp' ψ X (comp' φ X a) :=
  rfl

@[simp]
theorem comp'_add {F G : LeftModule k A} (φ ψ : F ⟶ G) (X : A) (a : F.obj.obj (op X)) :
    comp' (φ + ψ) X a = comp' φ X a + comp' ψ X a :=
  rfl

@[simp]
theorem comp'_smul {F G : LeftModule k A} (r : k) (φ : F ⟶ G) (X : A) (a : F.obj.obj (op X)) :
    comp' (r • φ) X a = r • comp' φ X a :=
  rfl

theorem hom_ext_comp' {F G : LeftModule k A} {φ ψ : F ⟶ G}
    (h : ∀ (X : A) (a : F.obj.obj (op X)), comp' φ X a = comp' ψ X a) : φ = ψ :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X =>
    ModuleCat.hom_ext (LinearMap.ext (h X.unop))))

/-- A morphism of linear presheaves from a natural family of linear maps. -/
def homMk' {F G : LeftModule k A} (φ : ∀ X : A, F.obj.obj (op X) →ₗ[k] G.obj.obj (op X))
    (h : ∀ {X Y : A} (f : X ⟶ Y) (a : F.obj.obj (op Y)), φ X (restr F f a) = restr G f (φ Y a)) :
    F ⟶ G :=
  ObjectProperty.homMk
    { app := fun X => ModuleCat.ofHom (φ X.unop)
      naturality := fun _ _ f => ModuleCat.hom_ext (LinearMap.ext (h f.unop)) }

namespace DayTensor

variable [MonoidalCategory A]

variable (F G : LeftModule k A)

/-- The values at a pair of objects of the external tensor product, with a morphism into their
tensor product. -/
abbrev Summand (X : A) (p : A × A) : Type w :=
  (X ⟶ p.1 ⊗ p.2) ⊗[k] (F.obj.obj (op p.1) ⊗[k] G.obj.obj (op p.2))

/-- The module of the formal combinations of `[f, a, b]`, trilinear in the three entries. -/
abbrev Pre (X : A) : Type w := ⨁ p : A × A, Summand F G X p

open Classical in
/-- The generator `[f, a, b]` before the relations. -/
def preMk {X Y Z : A} (f : X ⟶ Y ⊗ Z) (a : F.obj.obj (op Y)) (b : G.obj.obj (op Z)) :
    Pre F G X :=
  DirectSum.lof k (A × A) (Summand F G X) (Y, Z) (f ⊗ₜ[k] (a ⊗ₜ[k] b))

/-- The relations `[f ≫ (g ⊗ h), a, b] = [f, F(g) a, G(h) b]`. -/
def rel (X : A) : Submodule k (Pre F G X) :=
  Submodule.span k {x | ∃ (Y Z Y' Z' : A) (f : X ⟶ Y ⊗ Z) (g : Y ⟶ Y') (h : Z ⟶ Z')
    (a : F.obj.obj (op Y')) (b : G.obj.obj (op Z')),
      x = preMk F G (f ≫ (g ⊗ₘ h)) a b - preMk F G f (restr F g a) (restr G h b)}

open Classical in
/-- Precomposition on the formal combinations. -/
def preRestr {X X' : A} (u : X' ⟶ X) : Pre F G X →ₗ[k] Pre F G X' :=
  DirectSum.toModule k (A × A) _ fun p =>
    DirectSum.lof k (A × A) (Summand F G X') p ∘ₗ
      TensorProduct.map (Linear.leftComp k (p.1 ⊗ p.2) u) LinearMap.id

variable {F G} in
theorem preRestr_preMk {X X' Y Z : A} (u : X' ⟶ X) (f : X ⟶ Y ⊗ Z) (a : F.obj.obj (op Y))
    (b : G.obj.obj (op Z)) : preRestr F G u (preMk F G f a b) = preMk F G (u ≫ f) a b := by
  classical
  rw [preRestr, preMk, DirectSum.toModule_lof]
  rfl

theorem rel_le_comap_preRestr {X X' : A} (u : X' ⟶ X) :
    rel F G X ≤ (rel F G X').comap (preRestr F G u) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨Y, Z, Y', Z', f, g, h, a, b, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, preRestr_preMk, preRestr_preMk,
    ← Category.assoc]
  exact Submodule.subset_span ⟨Y, Z, Y', Z', u ≫ f, g, h, a, b, rfl⟩

/-- The value of the Day convolution at `X`. -/
abbrev Val (X : A) : Type w := Pre F G X ⧸ rel F G X

variable {F G} in
/-- Two linear maps out of the formal combinations agree if they do on the generators. -/
theorem pre_ext {X : A} {M : Type w} [AddCommGroup M] [Module k M] {φ ψ : Pre F G X →ₗ[k] M}
    (h : ∀ (Y Z : A) (f : X ⟶ Y ⊗ Z) (a : F.obj.obj (op Y)) (b : G.obj.obj (op Z)),
      φ (preMk F G f a b) = ψ (preMk F G f a b)) : φ = ψ := by
  classical
  refine DirectSum.linearMap_ext k fun p => ?_
  refine TensorProduct.ext' fun f t => ?_
  induction t using TensorProduct.induction_on with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  | tmul a b => exact h p.1 p.2 f a b

/-- The presheaf of values of the Day convolution. -/
def valFunctor : Aᵒᵖ ⥤ ModuleCat.{w} k where
  obj X := ModuleCat.of k (Val F G X.unop)
  map u := ModuleCat.ofHom (Submodule.mapQ _ _ (preRestr F G u.unop)
    (rel_le_comap_preRestr F G u.unop))
  map_id X := by
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (pre_ext fun Y Z f a b => ?_))
    change Submodule.mkQ _ (preRestr F G (𝟙 X.unop) (preMk F G f a b)) = _
    rw [preRestr_preMk, Category.id_comp]
    rfl
  map_comp u v := by
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (pre_ext fun Y Z f a b => ?_))
    change Submodule.mkQ _ (preRestr F G (v.unop ≫ u.unop) (preMk F G f a b)) =
      Submodule.mkQ _ (preRestr F G v.unop (preRestr F G u.unop (preMk F G f a b)))
    rw [preRestr_preMk, preRestr_preMk, preRestr_preMk, Category.assoc]

/-- The Day convolution of two linear presheaves. -/
def conv : LeftModule k A :=
  ⟨valFunctor F G, fun X Y r f g => by
    refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (pre_ext fun Y' Z' h a b => ?_))
    change Submodule.mkQ (rel F G X) (preRestr F G (r • f + g) (preMk F G h a b)) =
      r • Submodule.mkQ (rel F G X) (preRestr F G f (preMk F G h a b)) +
        Submodule.mkQ (rel F G X) (preRestr F G g (preMk F G h a b))
    rw [preRestr_preMk, preRestr_preMk, preRestr_preMk, ← map_smul, ← map_add]
    congr 1
    simp only [preMk, Preadditive.add_comp, Linear.smul_comp, TensorProduct.add_tmul, map_add,
      ← TensorProduct.smul_tmul', map_smul]⟩

variable {F G}

/-- The element of the Day convolution at `Y ⊗ Z` given by `a ∈ F(Y)` and `b ∈ G(Z)`, bilinear
in the two. -/
def tmul {Y Z : A} :
    F.obj.obj (op Y) →ₗ[k] G.obj.obj (op Z) →ₗ[k] (conv F G).obj.obj (op (Y ⊗ Z)) :=
  LinearMap.mk₂ k
    (fun a b => (Submodule.mkQ (rel F G (Y ⊗ Z)) (preMk F G (𝟙 (Y ⊗ Z)) a b) :
      Val F G (Y ⊗ Z)))
    (fun a a' b => by simp only [preMk, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add];
                      rfl)
    (fun r a b => by
      simp only [preMk, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul]
      rfl)
    (fun a b b' => by simp only [preMk, TensorProduct.tmul_add, map_add]; rfl)
    (fun r a b => by simp only [preMk, TensorProduct.tmul_smul, map_smul]; rfl)

theorem mkQ_preMk {X Y Z : A} (f : X ⟶ Y ⊗ Z) (a : F.obj.obj (op Y)) (b : G.obj.obj (op Z)) :
    (Submodule.mkQ (rel F G X) (preMk F G f a b) : Val F G X) =
      restr (conv F G) f (tmul a b) := by
  change _ = Submodule.mkQ _ (preRestr F G f (preMk F G (𝟙 (Y ⊗ Z)) a b))
  rw [preRestr_preMk, Category.comp_id]

/-- The defining relation: `tmul` is natural. -/
theorem tmul_restr {Y Y' Z Z' : A} (g : Y ⟶ Y') (h : Z ⟶ Z') (a : F.obj.obj (op Y'))
    (b : G.obj.obj (op Z')) :
    tmul (restr F g a) (restr G h b) = restr (conv F G) (g ⊗ₘ h) (tmul a b) := by
  refine Eq.trans ?_ (mkQ_preMk (g ⊗ₘ h) a b)
  refine ((Submodule.Quotient.eq (rel F G (Y ⊗ Z))).2 (Submodule.subset_span
    ⟨Y, Z, Y', Z', 𝟙 _, g, h, a, b, ?_⟩)).symm
  rw [Category.id_comp]

theorem tmul_restr_left {Y Y' Z : A} (g : Y ⟶ Y') (a : F.obj.obj (op Y'))
    (b : G.obj.obj (op Z)) : tmul (restr F g a) b = restr (conv F G) (g ▷ Z) (tmul a b) := by
  rw [← tensorHom_id, ← tmul_restr, restr_id]

theorem tmul_restr_right {Y Z Z' : A} (h : Z ⟶ Z') (a : F.obj.obj (op Y))
    (b : G.obj.obj (op Z')) : tmul a (restr G h b) = restr (conv F G) (Y ◁ h) (tmul a b) := by
  rw [← id_tensorHom, ← tmul_restr, restr_id]

/-- The elements `restr f (tmul a b)` generate the values of the Day convolution. -/
theorem induction {X : A} {motive : (conv F G).obj.obj (op X) → Prop}
    (x : (conv F G).obj.obj (op X)) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (gen : ∀ (Y Z : A) (f : X ⟶ Y ⊗ Z) (a : F.obj.obj (op Y)) (b : G.obj.obj (op Z)),
      motive (restr (conv F G) f (tmul a b))) : motive x := by
  classical
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (rel F G X) x
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero]; exact zero
  | of p t =>
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero
    | add u v hu hv => rw [map_add, map_add]; exact add _ _ hu hv
    | tmul f t =>
      induction t using TensorProduct.induction_on with
      | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]; exact zero
      | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add]; exact add _ _ hu hv
      | tmul a b =>
        have := gen p.1 p.2 f a b
        rw [← mkQ_preMk] at this
        exact this
  | add u v hu hv => rw [map_add]; exact add _ _ hu hv

/-- Morphisms out of a Day convolution agree if they agree on the elements `tmul a b`. -/
theorem hom_ext {H : LeftModule k A} {φ ψ : conv F G ⟶ H}
    (h : ∀ (Y Z : A) (a : F.obj.obj (op Y)) (b : G.obj.obj (op Z)),
      comp' φ (Y ⊗ Z) (tmul a b) = comp' ψ (Y ⊗ Z) (tmul a b)) : φ = ψ := by
  refine hom_ext_comp' fun X x => ?_
  induction x using induction with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | gen Y Z f a b => rw [comp'_restr, comp'_restr, h]

variable {H : LeftModule k A}
  (α : ∀ Y Z : A, F.obj.obj (op Y) →ₗ[k] G.obj.obj (op Z) →ₗ[k] H.obj.obj (op (Y ⊗ Z)))
  (hα : ∀ ⦃Y Y' Z Z' : A⦄ (g : Y ⟶ Y') (h : Z ⟶ Z') (a : F.obj.obj (op Y'))
    (b : G.obj.obj (op Z')), α Y Z (restr F g a) (restr G h b) = restr H (g ⊗ₘ h) (α Y' Z' a b))

open Classical in
/-- The extension of a bilinear family to the formal combinations. -/
def preDesc (X : A) : Pre F G X →ₗ[k] H.obj.obj (op X) :=
  DirectSum.toModule k (A × A) _ fun p => TensorProduct.lift
    (LinearMap.mk₂ k (fun f t => restr H f (TensorProduct.lift (α p.1 p.2) t))
      (fun f f' t => restr_add H f f' _) (fun r f t => restr_smul H r f _)
      (fun f t t' => by rw [map_add, map_add]) (fun r f t => by rw [map_smul, map_smul]))

theorem preDesc_preMk {X Y Z : A} (f : X ⟶ Y ⊗ Z) (a : F.obj.obj (op Y))
    (b : G.obj.obj (op Z)) : preDesc α X (preMk F G f a b) = restr H f (α Y Z a b) := by
  classical
  rw [preDesc, preMk, DirectSum.toModule_lof]
  rfl

include hα in
theorem rel_le_ker_preDesc (X : A) : rel F G X ≤ LinearMap.ker (preDesc α X) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨Y, Z, Y', Z', f, g, h, a, b, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, preDesc_preMk, preDesc_preMk, hα, restr_restr,
    sub_self]

/-- The component at `X` of the morphism that a natural bilinear family induces. -/
def descApp (X : A) : (conv F G).obj.obj (op X) →ₗ[k] H.obj.obj (op X) :=
  Submodule.liftQ (rel F G X) (preDesc α X) (rel_le_ker_preDesc α hα X)

theorem descApp_restr_tmul {X Y Z : A} (f : X ⟶ Y ⊗ Z) (a : F.obj.obj (op Y))
    (b : G.obj.obj (op Z)) :
    descApp α hα X (restr (conv F G) f (tmul a b)) = restr H f (α Y Z a b) := by
  rw [← mkQ_preMk]
  exact preDesc_preMk α f a b

/-- The morphism out of a Day convolution that a natural bilinear family induces. -/
def desc : conv F G ⟶ H :=
  homMk' (descApp α hα) fun {X Y} f x => by
    induction x using induction with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | gen Y' Z' g a b => rw [restr_restr, descApp_restr_tmul, descApp_restr_tmul, restr_restr]

@[simp]
theorem desc_tmul {Y Z : A} (a : F.obj.obj (op Y)) (b : G.obj.obj (op Z)) :
    comp' (desc α hα) (Y ⊗ Z) (tmul a b) = α Y Z a b := by
  have := descApp_restr_tmul α hα (𝟙 (Y ⊗ Z)) a b
  rwa [restr_id, restr_id] at this

end DayTensor

end Linear

end CategoryTheory
