import Canon.Geometry.Manifold.Bordism.TwoCob
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Skeletal


open CategoryTheory MonoidalCategory Filter Topology Set
open scoped Manifold

noncomputable section

universe u v w

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

abbrev GradedExt (X Y : C) : Type w := DirectSum ℕ fun n => Ext X Y n

def GradedExt.comp {X Y Z : C} : GradedExt X Y →+ GradedExt Y Z →+ GradedExt X Z :=
  DirectSum.toAddMonoid fun a => AddMonoidHom.mk' (fun α => DirectSum.toAddMonoid fun b =>
    AddMonoidHom.mk' (fun β => DirectSum.of (fun n => Ext X Z n) (a + b) (α.comp β rfl))
      fun β β' => by rw [Ext.comp_add, map_add])
    fun α α' => DirectSum.addHom_ext fun b β => by simp [Ext.add_comp]

def ExtCategory {ι : Type*} (_F : ι → C) : Type _ := ι

def ExtCategory.of {ι : Type*} (F : ι → C) (i : ι) : ExtCategory F := i

instance {ι : Type*} (F : ι → C) : Category.{w} (ExtCategory F) where
  Hom Y Z := GradedExt (F Y) (F Z)
  id Y := DirectSum.of (fun n => Ext (F Y) (F Y) n) 0 (Ext.mk₀ (𝟙 (F Y)))
  comp f g := GradedExt.comp f g
  id_comp {Y Z} f := by
    induction f using DirectSum.induction_on with
    | zero => exact map_zero _
    | add x y hx hy => rw [map_add, hx, hy]
    | of n β =>
      simp only [GradedExt.comp, DirectSum.toAddMonoid_of, AddMonoidHom.mk'_apply]
      have key : ∀ c (h : 0 + n = c), DirectSum.of (fun n => Ext (F Y) (F Z) n) (0 + n)
          ((Ext.mk₀ (𝟙 (F Y))).comp β rfl) = DirectSum.of _ c ((Ext.mk₀ (𝟙 (F Y))).comp β h) := by
        rintro c rfl; rfl
      rw [key n (zero_add n), Ext.mk₀_id_comp]
  comp_id {Y Z} f := by
    induction f using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, AddMonoidHom.add_apply, hx, hy]
    | of n β => simp [GradedExt.comp]
  assoc {Y₀ Y₁ Y₂ Y₃} f g h := by
    induction f using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, AddMonoidHom.add_apply, hx, hy]
    | of a α =>
      induction g using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, AddMonoidHom.add_apply, hx, hy]
      | of b β =>
        induction h using DirectSum.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | of c γ =>
          simp only [GradedExt.comp, DirectSum.toAddMonoid_of, AddMonoidHom.mk'_apply]
          have key : ∀ d (e : a + b + c = d), DirectSum.of (fun n => Ext (F Y₀) (F Y₃) n)
              (a + b + c) ((α.comp β rfl).comp γ rfl) =
                DirectSum.of _ d ((α.comp β rfl).comp γ e) := by rintro d rfl; rfl
          rw [key _ (Nat.add_assoc a b c), Ext.comp_assoc α β γ rfl rfl (Nat.add_assoc a b c)]

instance {ι : Type*} (F : ι → C) : Preadditive (ExtCategory F) where
  homGroup Y Z := inferInstanceAs (AddCommGroup (GradedExt (F Y) (F Z)))
  add_comp X Y Z f f' g := by
    obtain ⟨f, rfl⟩ : ∃ f₀ : GradedExt (F X) (F Y), f₀ = f := ⟨f, rfl⟩
    exact DFunLike.congr_fun (map_add GradedExt.comp f f') g
  comp_add X Y Z f g g' := by
    obtain ⟨g, rfl⟩ : ∃ g₀ : GradedExt (F Y) (F Z), g₀ = g := ⟨g, rfl⟩
    exact map_add (GradedExt.comp f) g g'

instance {ι : Type*} (F : ι → C) {R : Type*} [Ring R] [Linear R C] : Linear R (ExtCategory F) where
  homModule Y Z := inferInstanceAs (Module R (GradedExt (F Y) (F Z)))
  smul_comp Y₀ Y₁ Y₂ r f g := by
    obtain ⟨f, rfl⟩ : ∃ f' : GradedExt (F Y₀) (F Y₁), f' = f := ⟨f, rfl⟩
    change GradedExt.comp (r • f) g = r • GradedExt.comp f g
    induction f using DirectSum.induction_on with
    | zero => simp only [smul_zero, map_zero, AddMonoidHom.zero_apply]
    | add x y hx hy => simp only [smul_add, map_add, AddMonoidHom.add_apply, hx, hy]
    | of a α =>
      induction g using DirectSum.induction_on with
      | zero => simp only [map_zero, smul_zero]
      | add x y hx hy => simp only [map_add, smul_add, hx, hy]
      | of b β =>
        simp only [GradedExt.comp, ← DirectSum.of_smul, DirectSum.toAddMonoid_of,
          AddMonoidHom.mk'_apply, Ext.smul_comp]
  comp_smul Y₀ Y₁ Y₂ f r g := by
    obtain ⟨g, rfl⟩ : ∃ g' : GradedExt (F Y₁) (F Y₂), g' = g := ⟨g, rfl⟩
    change GradedExt.comp f (r • g) = r • GradedExt.comp f g
    induction f using DirectSum.induction_on with
    | zero => simp only [map_zero, AddMonoidHom.zero_apply, smul_zero]
    | add x y hx hy => simp only [map_add, AddMonoidHom.add_apply, hx, hy, smul_add]
    | of a α =>
      induction g using DirectSum.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
      | of b β =>
        simp only [GradedExt.comp, ← DirectSum.of_smul, DirectSum.toAddMonoid_of,
          AddMonoidHom.mk'_apply, Ext.comp_smul]

end CategoryTheory.Abelian

namespace ClosedOrientedManifold.Cobordism

/-- The *positive boundary* condition of string topology: every component of the surface `W` meets
the outgoing end.  Such surfaces act on the chains of the free loop space of a closed oriented
manifold.  The disc from the empty manifold to the circle is one of them and gives the fundamental
class; the disc from the circle to the empty manifold is not.  On cochains the operations go the
other way, and the condition is on the incoming end. -/
def IsNoncompact {Y₀ Y₁ : ClosedOrientedManifold.{u} 1} (W : Cobordism Y₀ Y₁) : Prop :=
  ∀ x : W.W, ∃ y : Y₁, W.inclOut y ∈ connectedComponent x

end ClosedOrientedManifold.Cobordism

open ClosedOrientedManifold in
structure StringTopologyOperations (C : OrientedBordismCategory.{u} 1) (S : DisjointUnionMonoidal C)
    {D : Type v} [Category.{w} D] [MonoidalCategory D] [SymmetricCategory D] (A : D) where
  obj : ClosedOrientedManifold.{u} 1 → D
  op : ∀ {Y₀ Y₁ : ClosedOrientedManifold.{u} 1} (W : Cobordism Y₀ Y₁), W.IsNoncompact →
    (obj Y₀ ⟶ obj Y₁)
  op_congr : ∀ {Y₀ Y₁ : ClosedOrientedManifold.{u} 1} (W W' : Cobordism Y₀ Y₁) hW hW',
    W.Diffeomorphic W' → op W hW = op W' hW'
  op_gluing : ∀ {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} 1} (W₁ : Cobordism Y₀ Y₁)
    (W₂ : Cobordism Y₁ Y₂) (W : Cobordism Y₀ Y₂) h₁ h₂ h, W₁.IsGluing W₂ W →
      op W h = op W₁ h₁ ≫ op W₂ h₂
  op_cylinder : ∀ {Y : ClosedOrientedManifold.{u} 1} (W : Cobordism Y Y) h,
    W.IsMappingCylinderFun id → op W h = 𝟙 (obj Y)
  objTensor : ∀ Y Y', obj (S.monoidal.tensorObj Y Y') ≅ obj Y ⊗ obj Y'
  op_tensor : ∀ {Y₀ Y₁ Y₀' Y₁' : ClosedOrientedManifold.{u} 1} (W : Cobordism Y₀ Y₁)
    (W' : Cobordism Y₀' Y₁')
    (V : Cobordism (S.monoidal.tensorObj Y₀ Y₀') (S.monoidal.tensorObj Y₁ Y₁')) hW hW' hV,
    V.IsDisjointUnion W W' (S.inl _ _) (S.inr _ _) (S.inl _ _) (S.inr _ _) →
      op V hV = (objTensor Y₀ Y₀').hom ≫ (op W hW ⊗ₘ op W' hW') ≫ (objTensor Y₁ Y₁').inv
  objEmpty : ∀ Y : ClosedOrientedManifold.{u} 1, IsEmpty Y → (obj Y ≅ 𝟙_ D)
  objCircle : ∀ Y : ClosedOrientedManifold.{u} 1, Nonempty (Y ≃ₜ Circle) → (obj Y ≅ A)
  op_twist : ∀ {Y Y' : ClosedOrientedManifold.{u} 1}
    (W : Cobordism (S.monoidal.tensorObj Y Y') (S.monoidal.tensorObj Y' Y)) h, S.IsTwist W →
      op W h = (objTensor Y Y').hom ≫ (β_ _ _).hom ≫ (objTensor Y' Y).inv
  op_associator : ∀ (X Y Z : ClosedOrientedManifold.{u} 1)
    (V : Cobordism (S.monoidal.tensorObj (S.monoidal.tensorObj X Y) Z)
      (S.monoidal.tensorObj X (S.monoidal.tensorObj Y Z)))
    (φ : S.monoidal.tensorObj (S.monoidal.tensorObj X Y) Z →
      S.monoidal.tensorObj X (S.monoidal.tensorObj Y Z)) h, V.IsMappingCylinderFun φ →
    (∀ x, φ (S.inl _ _ (S.inl X Y x)) = S.inl _ _ x) →
    (∀ z, φ (S.inr _ _ z) = S.inr X _ (S.inr Y Z z)) →
    (∀ y, φ (S.inl _ _ (S.inr X Y y)) = S.inr _ _ (S.inl _ Z y)) →
      op V h = (objTensor _ Z).hom ≫ ((objTensor X Y).hom ▷ obj Z) ≫ (α_ _ _ _).hom ≫
        (obj X ◁ (objTensor Y Z).inv) ≫ (objTensor X _).inv
  op_leftUnitor : ∀ (X : ClosedOrientedManifold.{u} 1)
    (V : Cobordism (S.monoidal.tensorObj S.monoidal.tensorUnit X) X)
    (φ : S.monoidal.tensorObj S.monoidal.tensorUnit X → X) h, V.IsMappingCylinderFun φ →
    (∀ x, φ (S.inr _ X x) = x) → op V h = (objTensor _ X).hom ≫
      ((objEmpty _ S.isEmpty_tensorUnit).hom ▷ obj X) ≫ (λ_ (obj X)).hom
  op_rightUnitor : ∀ (X : ClosedOrientedManifold.{u} 1)
    (V : Cobordism (S.monoidal.tensorObj X S.monoidal.tensorUnit) X)
    (φ : S.monoidal.tensorObj X S.monoidal.tensorUnit → X) h, V.IsMappingCylinderFun φ →
    (∀ x, φ (S.inl X _ x) = x) → op V h = (objTensor X _).hom ≫
      (obj X ◁ (objEmpty _ S.isEmpty_tensorUnit).hom) ≫ (ρ_ (obj X)).hom

def LocalSystemModuli (G : Type v) [Group G] (X : Type u) [TopologicalSpace X] : Type _ :=
  Skeleton (FundamentalGroupoid X ⥤ SingleObj G)

variable {A Ā L : Type*} [TopologicalSpace A] [TopologicalSpace Ā]

def HasLimitAtStratum (ι : A → Ā) (β : L → Ā) (f : A → ℝ) : Prop :=
  ∀ p, ∃ c : ℝ, Tendsto f (comap ι (𝓝 (β p))) (𝓝 c)

def limitSubalgebra (ι : A → Ā) (β : L → Ā) : Subalgebra ℝ (A → ℝ) where
  carrier := {f | HasLimitAtStratum ι β f}
  mul_mem' hf hg p := let ⟨a, ha⟩ := hf p; let ⟨b, hb⟩ := hg p; ⟨a * b, ha.mul hb⟩
  add_mem' hf hg p := let ⟨a, ha⟩ := hf p; let ⟨b, hb⟩ := hg p; ⟨a + b, ha.add hb⟩
  algebraMap_mem' r _ := ⟨r, tendsto_const_nhds⟩

def functionsWithLimit (O : Subalgebra ℝ (A → ℝ)) (ι : A → Ā) (β : L → Ā) : Subalgebra ℝ (A → ℝ) :=
  O ⊓ limitSubalgebra ι β

def restrictionAtStratum (O : Subalgebra ℝ (A → ℝ)) (ι : A → Ā) (β : L → Ā) :
    functionsWithLimit O ι β → L → ℝ :=
  fun f p => limUnder (comap ι (𝓝 (β p))) (f : A → ℝ)
