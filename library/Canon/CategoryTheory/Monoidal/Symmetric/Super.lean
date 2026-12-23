import Canon.CategoryTheory.Monoidal.Semisimplification
import Canon.CategoryTheory.Monoidal.Fusion.Braided
import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.Coalgebra.Basic


noncomputable section

universe w v u

open CategoryTheory MonoidalCategory Limits DirectSum TensorProduct

variable {k : Type w} [Field k]

section Superalgebra

variable {V : Type*} [AddCommGroup V] [Module k V] (𝒱 : ZMod 2 → Submodule k V)
  [Decomposition 𝒱] {A : Type*} [Ring A] [Algebra k A] (𝒜 : ZMod 2 → Submodule k A)

def DirectSum.superParity : V →ₗ[k] V :=
  (𝒱 0).subtype ∘ₗ component k (ZMod 2) (fun i => 𝒱 i) 0 ∘ₗ (decomposeLinearEquiv 𝒱).toLinearMap -
    (𝒱 1).subtype ∘ₗ component k (ZMod 2) (fun i => 𝒱 i) 1 ∘ₗ (decomposeLinearEquiv 𝒱).toLinearMap


@[simp] lemma DirectSum.superParity_apply (x : V) :
    superParity 𝒱 x = (decompose 𝒱 x 0 : V) - decompose 𝒱 x 1 := rfl


def GradedAlgebra.IsSupercommutative : Prop :=
  ∀ (i j : ZMod 2) (a b : A), a ∈ 𝒜 i → b ∈ 𝒜 j → a * b = (-1) ^ (i.val * j.val) * (b * a)

variable [GradedAlgebra 𝒜]

abbrev GradedAlgebra.IsSupercommutative.evenCommRing {𝒜 : ZMod 2 → Submodule k A} [GradedAlgebra 𝒜]
    (h : GradedAlgebra.IsSupercommutative (A := A) (k := k) 𝒜) : CommRing (𝒜 0) :=
  { SetLike.GradeZero.instRing 𝒜 with
    mul_comm := fun a b => Subtype.ext (by
      simpa only [SetLike.GradeZero.coe_mul, ZMod.val_zero, mul_zero, pow_zero, one_mul] using
        h 0 0 a b a.2 b.2) }

/-- The graded algebra `A` with its coalgebra structure is a Hopf superalgebra, a Hopf algebra in
super vector spaces: the coproduct is even and is an algebra map to `A ⊗ A` with its signed product,
the counit is an even algebra map, and there is an antipode. The product of `A` need not be
supercommutative.
See more: egno-tensor-categories p.321 -/
structure GradedAlgebra.IsHopfSuperalgebra [Coalgebra k A] : Prop where
  comul_mem (i : ZMod 2) (a : A) : a ∈ 𝒜 i → CoalgebraStruct.comul (R := k) a ∈
    ⨆ j : ZMod 2, LinearMap.range (TensorProduct.map (𝒜 j).subtype (𝒜 (i - j)).subtype)
  comul_one : CoalgebraStruct.comul (R := k) (1 : A) = 1 ⊗ₜ 1
  comul_mul (a b : A) : GradedTensorProduct.of k 𝒜 𝒜 (CoalgebraStruct.comul (a * b)) =
    GradedTensorProduct.of k 𝒜 𝒜 (CoalgebraStruct.comul a) *
      GradedTensorProduct.of k 𝒜 𝒜 (CoalgebraStruct.comul b)
  counit_odd (a : A) : a ∈ 𝒜 1 → CoalgebraStruct.counit (R := k) a = 0
  counit_one : CoalgebraStruct.counit (R := k) (1 : A) = 1
  counit_mul (a b : A) : CoalgebraStruct.counit (R := k) (a * b) =
    CoalgebraStruct.counit (R := k) a * CoalgebraStruct.counit (R := k) b
  exists_antipode : ∃ S : A →ₗ[k] A,
    LinearMap.mul' k A ∘ₗ S.rTensor A ∘ₗ CoalgebraStruct.comul = Algebra.linearMap k A ∘ₗ
      CoalgebraStruct.counit ∧
    LinearMap.mul' k A ∘ₗ S.lTensor A ∘ₗ CoalgebraStruct.comul = Algebra.linearMap k A ∘ₗ
      CoalgebraStruct.counit

/-- A supercommutative Hopf superalgebra: the functions on an affine supergroup. For the notion
without supercommutativity see `GradedAlgebra.IsHopfSuperalgebra`. -/
structure HopfSuperalgebra [Coalgebra k A] : Prop extends GradedAlgebra.IsHopfSuperalgebra 𝒜 where
  supercomm : GradedAlgebra.IsSupercommutative 𝒜

def HopfSuperalgebra.spec [Coalgebra k A] (_ : HopfSuperalgebra 𝒜) {R : Type*} [Ring R]
    [Algebra k R] (ℛ : ZMod 2 → Submodule k R) [GradedAlgebra ℛ]
    (_ : GradedAlgebra.IsSupercommutative ℛ) :
    Set (A →ₐ[k] R) :=
  {f | ∀ i a, a ∈ 𝒜 i → f a ∈ ℛ i}

structure HopfSuperalgebra.ParityElement [Coalgebra k A] (_ : HopfSuperalgebra 𝒜) where
  z : A →ₐ[k] k
  map_odd (a : A) : a ∈ 𝒜 1 → z a = 0
  sq : LinearMap.mul' k k ∘ₗ TensorProduct.map z.toLinearMap z.toLinearMap ∘ₗ
    CoalgebraStruct.comul = CoalgebraStruct.counit
  ad : (TensorProduct.rid k A).toLinearMap ∘ₗ
    TensorProduct.map ((TensorProduct.lid k A).toLinearMap ∘ₗ
      TensorProduct.map z.toLinearMap LinearMap.id) z.toLinearMap ∘ₗ
      (CoalgebraStruct.comul (R := k) (A := A)).rTensor A ∘ₗ CoalgebraStruct.comul = superParity 𝒜

structure SuperComodule [Coalgebra k A] extends RightComodule k A V where
  coact_mem (i : ZMod 2) (v : V) : v ∈ 𝒱 i → coact v ∈
    ⨆ j : ZMod 2, LinearMap.range (TensorProduct.map (𝒱 j).subtype (𝒜 (i - j)).subtype)

def SuperComodule.IsRepGz [Coalgebra k A] {h : HopfSuperalgebra 𝒜} (z : h.ParityElement)
    (ρ : SuperComodule 𝒱 𝒜) : Prop :=
  (TensorProduct.rid k V).toLinearMap ∘ₗ z.z.toLinearMap.lTensor V ∘ₗ ρ.coact = superParity 𝒱

end Superalgebra

namespace Matrix

variable {R : Type*} [Ring R] [Algebra k R] (ℛ : ZMod 2 → Submodule k R) [GradedAlgebra ℛ]
  {m n : ℕ}

def IsSuperEven (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) : Prop :=
  ∀ i j, M i j ∈
    ℛ ((Sum.elim (fun _ => 0) (fun _ => 1) i : ZMod 2) + Sum.elim (fun _ => 0) (fun _ => 1) j)

def generalLinearSupergroup (m n : ℕ) : Subgroup (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R)ˣ :=
  have hmul : ∀ M N : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R,
      IsSuperEven ℛ M → IsSuperEven ℛ N → IsSuperEven ℛ (M * N) := fun M N hM hN i j => by
    rw [mul_apply]
    refine Submodule.sum_mem _ fun l _ => ?_
    have e : ∀ a b c : ZMod 2, a + b + (b + c) = a + c := by decide
    exact e _ (Sum.elim (fun _ => 0) (fun _ => 1) l) _ ▸ SetLike.mul_mem_graded (hM i l) (hN l j)
  have h1 : IsSuperEven ℛ (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · rw [one_apply_eq, (by decide : ∀ a : ZMod 2, a + a = 0)]; exact SetLike.one_mem_graded ℛ
    · rw [one_apply_ne hij]; exact zero_mem _
  { carrier := {U | IsSuperEven ℛ U.1 ∧ IsSuperEven ℛ (U⁻¹).1}
    one_mem' := ⟨h1, h1⟩
    mul_mem' := fun hU hV => ⟨hmul _ _ hU.1 hV.1, by
      simpa only [_root_.mul_inv_rev, Units.val_mul] using hmul _ _ hV.2 hU.2⟩
    inv_mem' := fun hU => ⟨hU.2, by simpa only [inv_inv] using hU.1⟩ }

def berezinian {ℛ : ZMod 2 → Submodule k R} [GradedAlgebra ℛ]
    (h : GradedAlgebra.IsSupercommutative ℛ)
    (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) : ℛ 0 :=
  letI := h.evenCommRing
  let D : Matrix (Fin n) (Fin n) (ℛ 0) := fun i j => decompose ℛ (M (.inr i) (.inr j)) 0
  let S : Matrix (Fin m) (Fin m) (ℛ 0) := (fun i j => decompose ℛ (M (.inl i) (.inl j)) 0) -
    fun i j => ⟨∑ a, ∑ b, (decompose ℛ (M (.inl i) (.inr a)) 1 : R) * (D⁻¹ a b : R) *
      decompose ℛ (M (.inr b) (.inl j)) 1, Submodule.sum_mem _ fun a _ => Submodule.sum_mem _
        fun b _ => by
          have := SetLike.mul_mem_graded (SetLike.mul_mem_graded (decompose ℛ
            (M (.inl i) (.inr a)) 1).2 (D⁻¹ a b).2) (decompose ℛ (M (.inr b) (.inl j)) 1).2
          rwa [show (1 : ZMod 2) + 0 + 1 = 0 by decide] at this⟩
  S.det * Ring.inverse D.det

def superTranspose (M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R :=
  fromBlocks M.toBlocks₁₁ᵀ M.toBlocks₂₁ᵀ (-M.toBlocks₁₂ᵀ) M.toBlocks₂₂ᵀ

def orthosymplecticSupergroup (h : GradedAlgebra.IsSupercommutative ℛ)
    (J₀ : Matrix (Fin m) (Fin m) k) (J₁ : Matrix (Fin n) (Fin n) k)
    (_ : J₀.IsSymm ∧ J₁ᵀ = -J₁ ∧ (∀ i, J₁ i i = 0) ∧ IsUnit (fromBlocks J₀ 0 0 J₁).det) :
    Subgroup (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R)ˣ :=
  have hst : ∀ M N : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R, IsSuperEven ℛ M →
      IsSuperEven ℛ N → superTranspose (M * N) = superTranspose N * superTranspose M := by
    have c0 : ∀ {p : ZMod 2} (a b : R), a ∈ ℛ 0 → b ∈ ℛ p → a * b = b * a := fun a b ha hb => by
      simpa only [ZMod.val_zero, zero_mul, pow_zero, one_mul] using h 0 _ a b ha hb
    have c0' : ∀ {p : ZMod 2} (a b : R), a ∈ ℛ p → b ∈ ℛ 0 → a * b = b * a := fun a b ha hb => by
      simpa only [ZMod.val_zero, mul_zero, pow_zero, one_mul] using h _ 0 a b ha hb
    have c1 : ∀ a b : R, a ∈ ℛ 1 → b ∈ ℛ 1 → a * b = -(b * a) := fun a b ha hb => by
      simpa only [ZMod.val_one, mul_one, pow_one, neg_one_mul] using h 1 1 a b ha hb
    intro M N hM hN
    ext (i | i) (j | j) <;>
      simp only [superTranspose, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, transpose_apply,
        Matrix.neg_apply, of_apply, mul_apply, Fintype.sum_sum_type, neg_mul, mul_neg,
        Finset.sum_neg_distrib, neg_add_rev]
    · rw [← Finset.sum_neg_distrib]; congr 1 <;> refine Finset.sum_congr rfl fun l _ => ?_
      · exact c0 _ _ (hM (.inl j) (.inl l)) (hN (.inl l) (.inl i))
      · exact c1 _ _ (hM (.inl j) (.inr l)) (hN (.inr l) (.inl i))
    · congr 1 <;> refine Finset.sum_congr rfl fun l _ => ?_
      · exact c0' _ _ (hM (.inr j) (.inl l)) (hN (.inl l) (.inl i))
      · exact c0 _ _ (hM (.inr j) (.inr l)) (hN (.inr l) (.inl i))
    · rw [add_comm]; congr 2 <;> refine Finset.sum_congr rfl fun l _ => ?_
      · exact c0 _ _ (hM (.inl j) (.inl l)) (hN (.inl l) (.inr i))
      · exact c0' _ _ (hM (.inl j) (.inr l)) (hN (.inr l) (.inr i))
    · rw [← Finset.sum_neg_distrib]; congr 1 <;> refine Finset.sum_congr rfl fun l _ => ?_
      · exact c1 _ _ (hM (.inr j) (.inl l)) (hN (.inl l) (.inr i))
      · exact c0 _ _ (hM (.inr j) (.inr l)) (hN (.inr l) (.inr i))
  have hmul : ∀ M N : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R,
      IsSuperEven ℛ M → IsSuperEven ℛ N → IsSuperEven ℛ (M * N) := fun M N hM hN i j => by
    rw [mul_apply]
    refine Submodule.sum_mem _ fun l _ => ?_
    have e : ∀ a b c : ZMod 2, a + b + (b + c) = a + c := by decide
    exact e _ (Sum.elim (fun _ => 0) (fun _ => 1) l) _ ▸ SetLike.mul_mem_graded (hM i l) (hN l j)
  have h1 : IsSuperEven ℛ (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · rw [one_apply_eq, (by decide : ∀ a : ZMod 2, a + a = 0)]; exact SetLike.one_mem_graded ℛ
    · rw [one_apply_ne hij]; exact zero_mem _
  have hst1 : superTranspose (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) = 1 := by
    rw [superTranspose, ← fromBlocks_one, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, transpose_one, transpose_one, transpose_zero,
      transpose_zero, neg_zero]
  { carrier := {U | (IsSuperEven ℛ U.1 ∧ IsSuperEven ℛ (U⁻¹).1) ∧ superTranspose U.1 *
      (fromBlocks J₀ 0 0 J₁).map (algebraMap k R) * U.1 =
        (fromBlocks J₀ 0 0 J₁).map (algebraMap k R)}
    one_mem' := ⟨⟨h1, h1⟩, by rw [Units.val_one, hst1, one_mul, mul_one]⟩
    mul_mem' := fun {U V} hU hV => ⟨⟨hmul _ _ hU.1.1 hV.1.1, by
      simpa only [_root_.mul_inv_rev, Units.val_mul] using hmul _ _ hV.1.2 hU.1.2⟩, by
      rw [Units.val_mul, hst _ _ hU.1.1 hV.1.1, ← Matrix.mul_assoc _ U.1 V.1,
        Matrix.mul_assoc (superTranspose V.1) (superTranspose U.1),
        Matrix.mul_assoc (superTranspose V.1), hU.2, hV.2]⟩
    inv_mem' := fun {U} hU => ⟨⟨hU.1.2, by simpa only [inv_inv] using hU.1.1⟩, by
      conv_lhs => rw [← hU.2]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hst _ _ hU.1.1 hU.1.2, Units.mul_inv, hst1,
        Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]⟩ }

end Matrix

namespace CategoryTheory

variable (k) (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

structure SuperFiberFunctor [BraidedCategory C] where
  toFunctor : C ⥤ ModuleCat.{w} k
  [monoidal : toFunctor.Monoidal]
  [additive : toFunctor.Additive]
  [linear : toFunctor.Linear k]
  [faithful : toFunctor.Faithful]
  [preservesFiniteLimits : PreservesFiniteLimits toFunctor]
  [preservesFiniteColimits : PreservesFiniteColimits toFunctor]
  finite (X : C) : Module.Finite k (toFunctor.obj X)
  grading (X : C) : ZMod 2 → Submodule k (toFunctor.obj X)
  [decomposition (X : C) : Decomposition (grading X)]
  map_decompose {X Y : C} (f : X ⟶ Y) (x : toFunctor.obj X) (i : ZMod 2) :
    (decompose (grading Y) ((toFunctor.map f).hom x) i : toFunctor.obj Y) =
      (toFunctor.map f).hom (decompose (grading X) x i)
  μ_mem (X Y : C) (i j : ZMod 2) (x : toFunctor.obj X) (y : toFunctor.obj Y) : x ∈ grading X i →
    y ∈ grading Y j → (Functor.LaxMonoidal.μ toFunctor X Y).hom (x ⊗ₜ y) ∈ grading (X ⊗ Y) (i + j)
  ε_mem : (Functor.LaxMonoidal.ε toFunctor).hom (1 : k) ∈ grading (𝟙_ C) 0
  map_braiding (X Y : C) (i j : ZMod 2) (x : toFunctor.obj X) (y : toFunctor.obj Y) :
    x ∈ grading X i → y ∈ grading Y j →
      (toFunctor.map (β_ X Y).hom).hom ((Functor.LaxMonoidal.μ toFunctor X Y).hom (x ⊗ₜ y)) =
        (-1 : k) ^ (i.val * j.val) • (Functor.LaxMonoidal.μ toFunctor Y X).hom (y ⊗ₜ x)

attribute [instance] SuperFiberFunctor.monoidal SuperFiberFunctor.additive
  SuperFiberFunctor.linear SuperFiberFunctor.faithful SuperFiberFunctor.preservesFiniteLimits
  SuperFiberFunctor.preservesFiniteColimits SuperFiberFunctor.decomposition

namespace SuperFiberFunctor

variable {k C} [BraidedCategory C] (F : SuperFiberFunctor k C)

def parity : F.toFunctor ⟶ F.toFunctor where
  app X := ModuleCat.ofHom (superParity (F.grading X))
  naturality X Y f := by
    ext x
    simp only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply, superParity_apply, F.map_decompose, map_sub]

abbrev CoendSummand (X : C) : Type w := Module.Dual k (F.toFunctor.obj X) ⊗[k] F.toFunctor.obj X

instance (X : C) : AddCommGroup (F.CoendSummand X) := TensorProduct.addCommGroup

instance (X : C) : Module k (F.CoendSummand X) := TensorProduct.leftModule

open Classical in
def coendRel : Submodule k (⨁ X : C, F.CoendSummand X) :=
  Submodule.span k {r | ∃ (X Y : C) (f : X ⟶ Y) (φ : Module.Dual k (F.toFunctor.obj Y))
    (x : F.toFunctor.obj X), r = lof k C F.CoendSummand X ((φ ∘ₗ (F.toFunctor.map f).hom) ⊗ₜ[k] x) -
      lof k C F.CoendSummand Y (φ ⊗ₜ[k] (F.toFunctor.map f).hom x)}

abbrev Coend : Type _ := (⨁ X : C, F.CoendSummand X) ⧸ F.coendRel

open Classical in
def coendCounit : F.Coend →ₗ[k] k :=
  F.coendRel.liftQ (toModule k C k fun X => contractLeft k (F.toFunctor.obj X)) <|
    Submodule.span_le.2 <| by
      rintro _ ⟨X, Y, f, φ, x, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, toModule_lof, contractLeft_apply,
        LinearMap.coe_comp, Function.comp_apply, sub_self]

open Classical in
def coendComul : F.Coend →ₗ[k] F.Coend ⊗[k] F.Coend :=
  have coev : ∀ {V W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      [FiniteDimensional k V] [FiniteDimensional k W] (f : V →ₗ[k] W),
      TensorProduct.map f LinearMap.id (coevaluation k V 1) =
        TensorProduct.map LinearMap.id f.dualMap (coevaluation k W 1) := by
    intro V W _ _ _ _ _ _ f
    apply ((TensorProduct.comm k _ _).trans (dualTensorHomEquiv k V W)).injective
    ext v
    simp only [dualTensorHomEquiv, coevaluation_apply_one, Module.Basis.coe_ofVectorSpace, map_sum,
      map_tmul, LinearMap.id_coe, id_eq, LinearEquiv.trans_apply, comm_tmul,
      LinearEquiv.ofBijective_apply, LinearMap.coe_sum, Finset.sum_apply, dualTensorHom_apply,
      Module.Basis.coord_apply, LinearMap.dualMap_apply]
    have h1 := (Module.Basis.ofVectorSpace k V).sum_repr v
    have h2 := (Module.Basis.ofVectorSpace k W).sum_repr (f v)
    simp only [Module.Basis.coe_ofVectorSpace] at h1 h2
    rw [h2]
    conv_rhs => rw [← h1]
    simp only [map_sum, map_smul]
  F.coendRel.liftQ (toModule k C _ fun X =>
      letI := F.finite X
      TensorProduct.map (F.coendRel.mkQ ∘ₗ lof k C F.CoendSummand X)
        (F.coendRel.mkQ ∘ₗ lof k C F.CoendSummand X) ∘ₗ
      TensorProduct.lift ((((TensorProduct.mapBilinear (RingHom.id k) (F.toFunctor.obj X)
        (Module.Dual k (F.toFunctor.obj X)) (F.CoendSummand X) (F.CoendSummand X)).compl₁₂
        (TensorProduct.mk k (Module.Dual k (F.toFunctor.obj X)) (F.toFunctor.obj X))
        (TensorProduct.mk k (Module.Dual k (F.toFunctor.obj X)) (F.toFunctor.obj X)).flip)).compr₂
        (LinearMap.applyₗ (coevaluation k (F.toFunctor.obj X) 1)))) <|
    Submodule.span_le.2 <| by
      rintro _ ⟨X, Y, f, φ, x, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, toModule_lof, LinearMap.coe_comp,
        Function.comp_apply, lift.tmul, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
        mapBilinear_apply, LinearMap.applyₗ_apply_apply]
      have := F.finite X
      have := F.finite Y
      have hA : (F.coendRel.mkQ ∘ₗ lof k C F.CoendSummand X) ∘ₗ
          TensorProduct.mk k _ _ (φ ∘ₗ (F.toFunctor.map f).hom) =
          ((F.coendRel.mkQ ∘ₗ lof k C F.CoendSummand Y) ∘ₗ TensorProduct.mk k _ _ φ) ∘ₗ
            (F.toFunctor.map f).hom := by
        ext v
        exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨X, Y, f, φ, v, rfl⟩)
      have hB : (F.coendRel.mkQ ∘ₗ lof k C F.CoendSummand Y) ∘ₗ
          (TensorProduct.mk k _ _).flip ((F.toFunctor.map f).hom x) =
          ((F.coendRel.mkQ ∘ₗ lof k C F.CoendSummand X) ∘ₗ (TensorProduct.mk k _ _).flip x) ∘ₗ
            (F.toFunctor.map f).hom.dualMap := by
        ext ψ
        symm
        exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨X, Y, f, ψ, x, rfl⟩)
      rw [sub_eq_zero, TensorProduct.map_map, TensorProduct.map_map, hA, hB]
      have := congrArg (TensorProduct.map
        ((F.coendRel.mkQ ∘ₗ lof k C F.CoendSummand Y) ∘ₗ TensorProduct.mk k _ _ φ)
        ((F.coendRel.mkQ ∘ₗ lof k C F.CoendSummand X) ∘ₗ (TensorProduct.mk k _ _).flip x))
        (coev (F.toFunctor.map f).hom)
      simpa only [TensorProduct.map_map, LinearMap.comp_id] using this

open Classical in
/-- The action of the parity `z` on the coend `H`: `[φ ⊗ x]` goes to `[φ ∘ z ⊗ z x]`. -/
def adParity : F.Coend →ₗ[k] F.Coend :=
  F.coendRel.mapQ F.coendRel (toModule k C _ fun X => lof k C F.CoendSummand X ∘ₗ
    TensorProduct.map (superParity (F.grading X)).dualMap (superParity (F.grading X))) <|
      Submodule.span_le.2 <| by
        rintro _ ⟨X, Y, f, φ, x, rfl⟩
        refine Submodule.subset_span ⟨X, Y, f, φ ∘ₗ superParity (F.grading Y),
          superParity (F.grading X) x, ?_⟩
        have hn : (F.toFunctor.map f).hom ∘ₗ superParity (F.grading X) =
            superParity (F.grading Y) ∘ₗ (F.toFunctor.map f).hom := by
          ext y
          simp only [LinearMap.coe_comp, Function.comp_apply, superParity_apply, map_sub,
            F.map_decompose]
        simp only [map_sub, toModule_lof, LinearMap.comp_apply, TensorProduct.map_tmul,
          LinearMap.dualMap_apply', LinearMap.comp_assoc, hn]
        rw [← LinearMap.comp_apply (F.toFunctor.map f).hom, hn, LinearMap.comp_apply]

open Classical in
/-- The product of the coend `H` of a functor to super vector spaces: for homogeneous `φ`, `x`, `ψ`
and `y`, the product of `[φ ⊗ x]` and `[ψ ⊗ y]` is `[(φ ⊗ ψ) ∘ δ ⊗ μ (x ⊗ y)]` times the sign
`(-1) ^ (|ψ| (|φ| + |x|))` of moving `ψ` past `φ ⊗ x`. The book *Tensor Categories* leaves this sign
out and modifies the coproduct instead; without the sign, `H` is not supercommutative in general. -/
def coendMul : F.Coend →ₗ[k] F.Coend →ₗ[k] F.Coend :=
  let m : ∀ X Y : C, F.CoendSummand X →ₗ[k] F.CoendSummand Y →ₗ[k] F.Coend := fun X Y =>
    TensorProduct.curry ((F.coendRel.mkQ ∘ₗ lof k C F.CoendSummand (X ⊗ Y)) ∘ₗ
      TensorProduct.map ((Functor.OplaxMonoidal.δ F.toFunctor X Y).hom.dualMap ∘ₗ
        dualDistrib k (F.toFunctor.obj X) (F.toFunctor.obj Y))
        (Functor.LaxMonoidal.μ F.toFunctor X Y).hom ∘ₗ
      (TensorProduct.tensorTensorTensorComm k _ _ _ _).toLinearMap)
  let B : (⨁ X, F.CoendSummand X) →ₗ[k] (⨁ Y, F.CoendSummand Y) →ₗ[k] F.Coend :=
    toModule k C _ fun X => (toModule k C _ fun Y => (m X Y).flip).flip
  have h2 : F.coendRel ≤ LinearMap.ker B.flip := Submodule.span_le.2 <| by
    rintro _ ⟨Y, Y', g, ψ, y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine DirectSum.linearMap_ext _ fun X => TensorProduct.ext' fun φ x => ?_
    simp only [map_sub, LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
      LinearMap.flip_apply, toModule_lof, curry_apply, LinearEquiv.coe_coe,
      tensorTensorTensorComm_tmul, map_tmul, Submodule.mkQ_apply, LinearMap.zero_comp,
      LinearMap.zero_apply, B, m]
    have hμ : (Functor.LaxMonoidal.μ F.toFunctor X Y').hom (x ⊗ₜ[k] (F.toFunctor.map g).hom y) =
        (F.toFunctor.map (X ◁ g)).hom ((Functor.LaxMonoidal.μ F.toFunctor X Y).hom (x ⊗ₜ[k] y)) :=
      congrArg (fun h => h.hom (x ⊗ₜ[k] y)) (Functor.LaxMonoidal.μ_natural_right F.toFunctor X g)
    have hδ : ((Functor.OplaxMonoidal.δ F.toFunctor X Y').hom.dualMap
        (dualDistrib k _ _ (φ ⊗ₜ[k] ψ))) ∘ₗ (F.toFunctor.map (X ◁ g)).hom =
        (Functor.OplaxMonoidal.δ F.toFunctor X Y).hom.dualMap
          (dualDistrib k _ _ (φ ⊗ₜ[k] (ψ ∘ₗ (F.toFunctor.map g).hom))) := by
      ext z
      have := congrArg (fun h => h.hom z) (Functor.OplaxMonoidal.δ_natural_right F.toFunctor X g)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_whiskerLeft] at this
      simp only [LinearMap.comp_apply, LinearMap.dualMap_apply]
      rw [← this]
      generalize (Functor.OplaxMonoidal.δ F.toFunctor X Y).hom z = t
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a b => rfl
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [sub_eq_zero, hμ, ← hδ]
    exact (Submodule.Quotient.eq _).2
      (Submodule.subset_span ⟨X ⊗ Y, X ⊗ Y', X ◁ g, _, _, rfl⟩)
  have h1 : F.coendRel ≤ LinearMap.ker (F.coendRel.liftQ B.flip h2).flip :=
    Submodule.span_le.2 <| by
    rintro _ ⟨X, X', f, φ, x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext _ fun Y =>
      TensorProduct.ext' fun ψ y => ?_)
    simp only [map_sub, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      LinearMap.sub_apply, LinearMap.flip_apply, Submodule.liftQ_apply, toModule_lof, curry_apply,
      LinearEquiv.coe_coe, tensorTensorTensorComm_tmul, map_tmul, LinearMap.zero_comp,
      LinearMap.zero_apply, B, m]
    have hμ : (Functor.LaxMonoidal.μ F.toFunctor X' Y).hom ((F.toFunctor.map f).hom x ⊗ₜ[k] y) =
        (F.toFunctor.map (f ▷ Y)).hom ((Functor.LaxMonoidal.μ F.toFunctor X Y).hom (x ⊗ₜ[k] y)) :=
      congrArg (fun h => h.hom (x ⊗ₜ[k] y)) (Functor.LaxMonoidal.μ_natural_left F.toFunctor f Y)
    have hδ : ((Functor.OplaxMonoidal.δ F.toFunctor X' Y).hom.dualMap
        (dualDistrib k _ _ (φ ⊗ₜ[k] ψ))) ∘ₗ (F.toFunctor.map (f ▷ Y)).hom =
        (Functor.OplaxMonoidal.δ F.toFunctor X Y).hom.dualMap
          (dualDistrib k _ _ ((φ ∘ₗ (F.toFunctor.map f).hom) ⊗ₜ[k] ψ)) := by
      ext z
      have := congrArg (fun h => h.hom z) (Functor.OplaxMonoidal.δ_natural_left F.toFunctor f Y)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_whiskerRight] at this
      simp only [LinearMap.comp_apply, LinearMap.dualMap_apply]
      rw [← this]
      generalize (Functor.OplaxMonoidal.δ F.toFunctor X Y).hom z = t
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a b => rfl
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [sub_eq_zero, hμ, ← hδ]
    exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨X ⊗ Y, X' ⊗ Y, f ▷ Y, _, _, rfl⟩)
  let M : F.Coend →ₗ[k] F.Coend →ₗ[k] F.Coend :=
    F.coendRel.liftQ (F.coendRel.liftQ B.flip h2).flip h1
  let p : ∀ (i : ZMod 2) (X : C), F.toFunctor.obj X →ₗ[k] F.toFunctor.obj X := fun i X =>
    (F.grading X i).subtype ∘ₗ component k (ZMod 2) (fun j => F.grading X j) i ∘ₗ
      (decomposeLinearEquiv (F.grading X)).toLinearMap
  let q : ∀ i : ZMod 2, F.Coend →ₗ[k] F.Coend := fun i =>
    F.coendRel.mapQ F.coendRel (toModule k C _ fun X => lof k C F.CoendSummand X ∘ₗ
      (p i X).dualMap.rTensor _) <| Submodule.span_le.2 <| by
        rintro _ ⟨X, Y, f, φ, x, rfl⟩
        refine Submodule.subset_span ⟨X, Y, f, φ ∘ₗ p i Y, x, ?_⟩
        have hn : (F.toFunctor.map f).hom ∘ₗ p i X = p i Y ∘ₗ (F.toFunctor.map f).hom :=
          LinearMap.ext fun y => (F.map_decompose f y i).symm
        simp only [map_sub, toModule_lof, LinearMap.comp_apply, LinearMap.rTensor_tmul,
          LinearMap.dualMap_apply', LinearMap.comp_assoc, hn]
  M.compl₂ (q 0) + M.compl₁₂ F.adParity (q 1)

open Classical in
def coendOne : F.Coend :=
  Submodule.Quotient.mk (lof k C F.CoendSummand (𝟙_ C)
    (((Functor.OplaxMonoidal.η F.toFunctor).hom : F.toFunctor.obj (𝟙_ C) →ₗ[k] k) ⊗ₜ
      (Functor.LaxMonoidal.ε F.toFunctor).hom (1 : k)))

open Classical in
def chiZ : F.Coend →ₗ[k] k :=
  F.coendRel.liftQ (toModule k C k fun X => contractLeft k _ ∘ₗ
    (superParity (F.grading X)).lTensor _) <| Submodule.span_le.2 <| by
      rintro _ ⟨X, Y, f, φ, x, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, toModule_lof, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.lTensor_tmul, superParity_apply, contractLeft_apply,
        F.map_decompose, sub_self]

def coendGrading (i : ZMod 2) : Submodule k F.Coend :=
  Module.End.eigenspace F.adParity ((-1) ^ i.val)

end SuperFiberFunctor

variable {C}

def MonoidalCategory.tensorPowRight (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => X ⊗ tensorPowRight X n

def MonoidalCategory.IsSubexponential (X : C) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, Order.krullDim (Subobject (tensorPowRight X n)) ≤ (c ^ n : ℕ)

variable (C) in
def MonoidalCategory.HasSubexponentialGrowth : Prop := ∀ X : C, IsSubexponential X

end CategoryTheory
