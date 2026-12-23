import Canon.CategoryTheory.Monoidal.TensorCategory.Grothendieck
import Canon.RingTheory.HopfAlgebra.Reconstruction
import Canon.CategoryTheory.Monoidal.Symmetric.LieObject
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory Opposite
open scoped MonObj ComonObj TensorProduct

namespace CategoryTheory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

abbrev InternalAffineScheme : Type _ := (CommMon C)ᵒᵖ

structure InternalAffineGroupScheme where
  X : C
  [hopf : HopfObj X]
  [comm : IsCommMonObj X]

attribute [instance] InternalAffineGroupScheme.hopf InternalAffineGroupScheme.comm

variable {C}

def InternalAffineGroupScheme.toAffineScheme (G : InternalAffineGroupScheme C) :
    InternalAffineScheme C := op ⟨G.X⟩

structure InternalAffineGroupScheme.Comod (G : InternalAffineGroupScheme C) where
  X : C
  coact : X ⟶ X ⊗ G.X
  counit : coact ≫ X ◁ ε[G.X] = (ρ_ X).inv
  coassoc : coact ≫ X ◁ Δ[G.X] = coact ≫ coact ▷ G.X ≫ (α_ X G.X G.X).hom

@[ext]
structure InternalAffineGroupScheme.Comod.Hom {G : InternalAffineGroupScheme C}
    (M N : G.Comod) where
  hom : M.X ⟶ N.X
  comm : hom ≫ N.coact = M.coact ≫ hom ▷ G.X

attribute [reassoc] InternalAffineGroupScheme.Comod.Hom.comm

instance InternalAffineGroupScheme.Comod.category (G : InternalAffineGroupScheme C) :
    Category G.Comod where
  Hom := InternalAffineGroupScheme.Comod.Hom
  id M := ⟨𝟙 M.X, by rw [id_whiskerRight, Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Category.assoc, g.comm, f.comm_assoc, comp_whiskerRight]⟩
  id_comp f := InternalAffineGroupScheme.Comod.Hom.ext (Category.id_comp f.hom)
  comp_id f := InternalAffineGroupScheme.Comod.Hom.ext (Category.comp_id f.hom)
  assoc f g h := InternalAffineGroupScheme.Comod.Hom.ext (Category.assoc f.hom g.hom h.hom)

namespace InternalAffineGroupScheme.Comod

variable {G : InternalAffineGroupScheme C}

def tensorCoact (M N : G.Comod) : M.X ⊗ N.X ⟶ (M.X ⊗ N.X) ⊗ G.X :=
  (M.coact ⊗ₘ N.coact) ≫ tensorμ M.X G.X N.X G.X ≫ (M.X ⊗ N.X) ◁ μ[G.X]

def tensorObj (M N : G.Comod) : G.Comod where
  X := M.X ⊗ N.X
  coact := tensorCoact M N
  counit := by
    have hnat : ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
        tensorμ M.X A N.X B ≫ (M.X ⊗ N.X) ◁ (f ⊗ₘ g) =
          (M.X ◁ f ⊗ₘ N.X ◁ g) ≫ tensorμ M.X A' N.X B' := fun f g => by
      simpa only [MonoidalCategory.whiskerLeft_id, id_tensorHom] using
        (tensorμ_natural (𝟙 M.X) f (𝟙 N.X) g).symm
    have hunit : ((ρ_ M.X).inv ⊗ₘ (ρ_ N.X).inv) ≫ tensorμ M.X (𝟙_ C) N.X (𝟙_ C) ≫
        (M.X ⊗ N.X) ◁ (λ_ (𝟙_ C)).hom = (ρ_ (M.X ⊗ N.X)).inv := by
      rw [tensorμ, braiding_tensorUnit_left]
      monoidal
    rw [tensorCoact, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      BimonObj.mul_counit, Comon.tensorObj_counit, MonoidalCategory.whiskerLeft_comp,
      reassoc_of% hnat, tensorHom_comp_tensorHom_assoc, M.counit, N.counit, hunit]
  coassoc := by
    let O := G.X
    have hnat : ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
        tensorμ M.X A N.X B ≫ (M.X ⊗ N.X) ◁ (f ⊗ₘ g) =
          (M.X ◁ f ⊗ₘ N.X ◁ g) ≫ tensorμ M.X A' N.X B' := fun f g => by
      simpa only [MonoidalCategory.whiskerLeft_id, id_tensorHom] using
        (tensorμ_natural (𝟙 M.X) f (𝟙 N.X) g).symm
    have hnat' : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
        tensorμ X O Y O ≫ (f ⊗ₘ g) ▷ (O ⊗ O) = (f ▷ O ⊗ₘ g ▷ O) ≫ tensorμ X' O Y' O :=
      fun f g => by
        simpa only [id_whiskerRight, tensorHom_id] using (tensorμ_natural f (𝟙 O) g (𝟙 O)).symm
    have hassoc : ∀ X A B Y A' B' : C,
        ((α_ X A B).hom ⊗ₘ (α_ Y A' B').hom) ≫ tensorμ X (A ⊗ B) Y (A' ⊗ B') ≫
          (X ⊗ Y) ◁ tensorμ A B A' B' =
        tensorμ (X ⊗ A) B (Y ⊗ A') B' ≫ tensorμ X A Y A' ▷ (B ⊗ B') ≫
          (α_ (X ⊗ Y) (A ⊗ A') (B ⊗ B')).hom := fun X A B Y A' B' => by
      simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom,
        BraidedCategory.braiding_tensor_right_hom]
      calc _ = 𝟙 _ ⊗≫ X ◁ ((A ◁ (β_ B Y).hom ▷ A') ▷ B') ⊗≫
            X ◁ (((β_ A Y).hom ▷ (B ⊗ A') ≫ (Y ⊗ A) ◁ (β_ B A').hom) ▷ B') ⊗≫ 𝟙 _ := by
            monoidal
        _ = 𝟙 _ ⊗≫ X ◁ ((A ◁ (β_ B Y).hom ▷ A') ▷ B') ⊗≫
            X ◁ (((A ⊗ Y) ◁ (β_ B A').hom ≫ (β_ A Y).hom ▷ (A' ⊗ B)) ▷ B') ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]
        _ = _ := by monoidal
    have hwhisker : ∀ {X Y Z Y' Z' : C} (f : Y ⟶ Y') (g : Z ⟶ Z'),
        (α_ X Y Z).hom ≫ X ◁ (f ⊗ₘ g) = (X ⊗ Y) ◁ g ≫ (X ◁ f) ▷ Z' ≫ (α_ X Y' Z').hom :=
      fun f g => by
        rw [tensorHom_def']
        monoidal
    calc tensorCoact M N ≫ (M.X ⊗ N.X) ◁ Δ[G.X]
        = (M.coact ⊗ₘ N.coact) ≫ ((M.coact ▷ O) ⊗ₘ (N.coact ▷ O)) ≫
            ((α_ M.X O O).hom ⊗ₘ (α_ N.X O O).hom) ≫ tensorμ M.X (O ⊗ O) N.X (O ⊗ O) ≫
            (M.X ⊗ N.X) ◁ tensorμ O O O O ≫ (M.X ⊗ N.X) ◁ (μ[O] ⊗ₘ μ[O]) := by
          rw [tensorCoact, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
            BimonObj.mul_comul, MonoidalCategory.whiskerLeft_comp, reassoc_of% hnat,
            tensorHom_comp_tensorHom_assoc, M.coassoc, N.coassoc,
            ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
            MonoidalCategory.whiskerLeft_comp]
      _ = (M.coact ⊗ₘ N.coact) ≫ ((M.coact ▷ O) ⊗ₘ (N.coact ▷ O)) ≫
            tensorμ (M.X ⊗ O) O (N.X ⊗ O) O ≫ tensorμ M.X O N.X O ▷ (O ⊗ O) ≫
            (α_ (M.X ⊗ N.X) (O ⊗ O) (O ⊗ O)).hom ≫ (M.X ⊗ N.X) ◁ (μ[O] ⊗ₘ μ[O]) := by
          rw [reassoc_of% hassoc]
      _ = (M.coact ⊗ₘ N.coact) ≫ ((M.coact ▷ O) ⊗ₘ (N.coact ▷ O)) ≫
            tensorμ (M.X ⊗ O) O (N.X ⊗ O) O ≫ tensorμ M.X O N.X O ▷ (O ⊗ O) ≫
            ((M.X ⊗ N.X) ⊗ (O ⊗ O)) ◁ μ[O] ≫ ((M.X ⊗ N.X) ◁ μ[O]) ▷ O ≫
            (α_ (M.X ⊗ N.X) O O).hom := by
          rw [hwhisker]
      _ = _ := by
          conv_rhs => rw [tensorCoact, comp_whiskerRight, comp_whiskerRight, Category.assoc,
            Category.assoc, Category.assoc, whisker_exchange_assoc, reassoc_of% hnat',
            Category.assoc, whisker_exchange_assoc]

def tensorUnit (G : InternalAffineGroupScheme C) : G.Comod where
  X := 𝟙_ C
  coact := (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η[G.X]
  counit := by
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, BimonObj.one_counit,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  coassoc := by
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Bimon.one_comul, tensorHom_def']
    monoidal

def tensorHom {M M' N N' : G.Comod} (f : M ⟶ M') (g : N ⟶ N') :
    tensorObj M N ⟶ tensorObj M' N' where
  hom := f.hom ⊗ₘ g.hom
  comm := by
    have hnat : tensorμ M.X G.X N.X G.X ≫ (f.hom ⊗ₘ g.hom) ▷ (G.X ⊗ G.X) =
        (f.hom ▷ G.X ⊗ₘ g.hom ▷ G.X) ≫ tensorμ M'.X G.X N'.X G.X := by
      simpa only [id_whiskerRight, tensorHom_id] using
        (tensorμ_natural f.hom (𝟙 G.X) g.hom (𝟙 G.X)).symm
    change (f.hom ⊗ₘ g.hom) ≫ tensorCoact M' N' = tensorCoact M N ≫ (f.hom ⊗ₘ g.hom) ▷ G.X
    rw [tensorCoact, tensorCoact, tensorHom_comp_tensorHom_assoc, Hom.comm, Hom.comm,
      ← tensorHom_comp_tensorHom_assoc, ← reassoc_of% hnat, Category.assoc,
      Category.assoc, whisker_exchange]

end InternalAffineGroupScheme.Comod

variable (V : C) [HasRightDual V]

def glComul : Vᘁ ⊗ V ⟶ (Vᘁ ⊗ V) ⊗ (Vᘁ ⊗ V) :=
  Vᘁ ◁ ((λ_ V).inv ≫ η_ V Vᘁ ▷ V ≫ (α_ V Vᘁ V).hom) ≫ (α_ Vᘁ V (Vᘁ ⊗ V)).inv

def glRel (A : CommMon C) (x y : Vᘁ ⊗ V ⟶ A.X) : Prop :=
  glComul V ≫ (x ⊗ₘ y) ≫ μ[A.X] = ε_ V Vᘁ ≫ η[A.X] ∧
    glComul V ≫ (β_ _ _).hom ≫ (x ⊗ₘ y) ≫ μ[A.X] = ε_ V Vᘁ ≫ η[A.X]

def matrixCoaction {A : C} (x : Vᘁ ⊗ V ⟶ A) : V ⟶ V ⊗ A :=
  (λ_ V).inv ≫ η_ V Vᘁ ▷ V ≫ (α_ V Vᘁ V).hom ≫ V ◁ x

def isometryRel (b : V ⊗ V ⟶ 𝟙_ C) (A : CommMon C) (x y : Vᘁ ⊗ V ⟶ A.X) : Prop :=
  glRel V A x y ∧ matrixCoaction V y ▷ V ≫ (α_ V A.X V).hom ≫ V ◁ (β_ A.X V).hom ≫
    (α_ V V A.X).inv ≫ b ▷ A.X = V ◁ matrixCoaction V x ≫ (α_ V V A.X).inv ≫ b ▷ A.X

def SymmetricCategory.canonicalDim {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] (X : D) [HasRightDual X] : 𝟙_ D ⟶ 𝟙_ D :=
  η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ

variable (k : Type w) [Field k] (D : Type u) [Category.{v} D]

def SymmetricCategory.HasNatDims [Preadditive D] [Linear k D] [MonoidalCategory D]
    [SymmetricCategory D] [RightRigidCategory D] : Prop :=
  ∀ X : D, ∃ n : ℕ, canonicalDim X = (n : k) • 𝟙 (𝟙_ D)

class IsPositiveSymmetricFusion [CharZero k] [Abelian D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D] [SymmetricCategory D] : Prop
    extends IsFusionCategory k D where
  hasNatDims : SymmetricCategory.HasNatDims k D

def IsJacobiMatrix : ObjectProperty (ℕ × ℕ → ModuleCat.{w} k) := fun V =>
  (∀ p, FiniteDimensional k (V p)) ∧
    ∃ N : ℕ, ∀ i j, i + N < j ∨ j + N < i → Subsingleton (V (i, j))

abbrev JacobiMatrixCat : Type _ := (IsJacobiMatrix k).FullSubcategory

def JacobiMatrixCat.tensorObj (V W : ℕ × ℕ → ModuleCat.{w} k) : ℕ × ℕ → ModuleCat.{w} k :=
  fun p => ModuleCat.of k (DirectSum ℕ fun j => V (p.1, j) ⊗[k] W (j, p.2))

def JacobiMatrixCat.unitObj : ℕ × ℕ → ModuleCat.{w} k := fun p =>
  if p.1 = p.2 then ModuleCat.of k k else ModuleCat.of k PUnit

def JacobiMatrixCat.dualObj (V : ℕ × ℕ → ModuleCat.{w} k) : ℕ × ℕ → ModuleCat.{w} k :=
  fun p => ModuleCat.of k (Module.Dual k (V (p.2, p.1)))

namespace JacobiMatrixCat

variable {k}

def tensor (V W : JacobiMatrixCat k) : JacobiMatrixCat k :=
  ⟨tensorObj k V.obj W.obj, by
    have hsum : ∀ {f : ℕ → Type w} [∀ j, AddCommGroup (f j)] [∀ j, Module k (f j)]
        [∀ j, FiniteDimensional k (f j)] (B : ℕ), (∀ j, B ≤ j → Subsingleton (f j)) →
        FiniteDimensional k (DirectSum ℕ f) := by
      intro f _ _ _ B h
      let L : ((j : Fin B) → f j) →ₗ[k] DirectSum ℕ f :=
        ∑ i : Fin B, DirectSum.lof k ℕ f i ∘ₗ LinearMap.proj i
      refine Module.Finite.of_surjective L fun x => ?_
      induction x using DirectSum.induction_on with
      | zero => exact ⟨0, map_zero L⟩
      | of j y =>
        by_cases hj : j < B
        · refine ⟨Pi.single (⟨j, hj⟩ : Fin B) y, ?_⟩
          rw [LinearMap.sum_apply, Finset.sum_eq_single (⟨j, hj⟩ : Fin B) (fun i _ hi => by
            rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hi, map_zero])
            (fun h => absurd (Finset.mem_univ _) h), LinearMap.comp_apply, LinearMap.proj_apply,
            Pi.single_eq_same]
          rfl
        · have := h j (not_lt.1 hj)
          exact ⟨0, by rw [map_zero, Subsingleton.elim y 0, map_zero]⟩
      | add x y hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a + b, map_add L a b⟩
    obtain ⟨hVf, NV, hVN⟩ := V.property
    obtain ⟨hWf, NW, hWN⟩ := W.property
    refine ⟨fun p => hsum (p.1 + NV + 1) fun j hj => ?_, NV + NW, fun i l hil => ?_⟩
    · have := hVN p.1 j (Or.inl (by omega))
      infer_instance
    · have : ∀ j, Subsingleton (V.obj (i, j) ⊗[k] W.obj (j, l)) := fun j => by
        by_cases hij : i + NV < j ∨ j + NV < i
        · have := hVN i j hij
          infer_instance
        · have := hWN j l (by omega)
          infer_instance
      change Subsingleton (DirectSum ℕ fun j => V.obj (i, j) ⊗[k] W.obj (j, l))
      infer_instance⟩

variable (k) in
def unit : JacobiMatrixCat k :=
  ⟨unitObj k, by
    refine ⟨fun p => ?_, 0, fun i j h => ?_⟩
    · unfold unitObj
      by_cases hp : p.1 = p.2
      · rw [if_pos hp]
        infer_instance
      · rw [if_neg hp]
        infer_instance
    · unfold unitObj
      rw [if_neg (show ¬ (i, j).1 = (i, j).2 by dsimp only; omega)]
      infer_instance⟩

def dual (V : JacobiMatrixCat k) : JacobiMatrixCat k :=
  ⟨dualObj k V.obj, by
    obtain ⟨hVf, N, hVN⟩ := V.property
    refine ⟨fun p => ?_, N, fun i j hij => ?_⟩
    · change FiniteDimensional k (Module.Dual k (V.obj (p.2, p.1)))
      infer_instance
    · have := hVN j i hij.symm
      change Subsingleton (Module.Dual k (V.obj (j, i)))
      exact ⟨fun f g => LinearMap.ext fun x => by
        rw [Subsingleton.elim x 0, map_zero, map_zero]⟩⟩

def tensorHom {V V' W W' : JacobiMatrixCat k} (f : V ⟶ V') (g : W ⟶ W') :
    tensor V W ⟶ tensor V' W' :=
  ObjectProperty.homMk fun p => ModuleCat.ofHom <| DirectSum.lmap fun j =>
    TensorProduct.map (f.hom (p.1, j)).hom (g.hom (j, p.2)).hom

def ev (V : JacobiMatrixCat k) : tensor (dual V) V ⟶ unit k :=
  ObjectProperty.homMk fun p => if h : p.1 = p.2 then
    ModuleCat.ofHom (DirectSum.toModule k ℕ k fun j =>
      contractLeft k (V.obj (j, p.1)) ∘ₗ TensorProduct.map LinearMap.id
        (eqToHom (by rw [h]) : V.obj (j, p.2) ⟶ V.obj (j, p.1)).hom) ≫
      eqToHom (if_pos h).symm
  else 0

def coev (V : JacobiMatrixCat k) : unit k ⟶ tensor V (dual V) :=
  ObjectProperty.homMk fun p => if h : p.1 = p.2 then
    eqToHom (if_pos h) ≫ ModuleCat.ofHom
      (∑ j ∈ Finset.range (p.2 + Classical.choose V.property.2 + 1),
        haveI := V.property.1 (p.2, j)
        DirectSum.lof k ℕ (fun j => V.obj (p.1, j) ⊗[k] Module.Dual k (V.obj (p.2, j))) j ∘ₗ
          TensorProduct.map (eqToHom (by rw [h]) : V.obj (p.2, j) ⟶ V.obj (p.1, j)).hom
            LinearMap.id ∘ₗ coevaluation k (V.obj (p.2, j)))
  else 0

end JacobiMatrixCat

end CategoryTheory

variable (k : Type w) [Field k] [Invertible (2 : k)] {G : Type u} [Group G]

def MonoidAlgebra.centralInvolutionRMatrix (z : G) (_ : z ∈ Subgroup.center G)
    (_ : z ^ 2 = 1) : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G :=
  (⅟2 : k) • (1 ⊗ₜ 1 + 1 ⊗ₜ of k G z + of k G z ⊗ₜ 1 - of k G z ⊗ₜ of k G z)

def MonoidAlgebra.twistedCentralInvolutionRMatrix (z : G) (hz : z ∈ Subgroup.center G)
    (hz2 : z ^ 2 = 1) (J : (MonoidAlgebra k G ⊗[k] MonoidAlgebra k G)ˣ) :
    MonoidAlgebra k G ⊗[k] MonoidAlgebra k G :=
  Algebra.TensorProduct.comm k _ _ (J⁻¹ : (MonoidAlgebra k G ⊗[k] MonoidAlgebra k G)ˣ).val *
    centralInvolutionRMatrix k z hz hz2 * J.val
