import Canon.CategoryTheory.Monoidal.Center.Unitary
import Canon.CategoryTheory.Linear.LinearTensor.Sanity
import Canon.Models.ToricCodePointed
import Canon.TensorCat.Centralizer
import Canon.TensorCat.DeligneProduct
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.Lemmas.CategoryTheory.MatTrace
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.PointedMonodromy
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.ZMod.Basic
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Contraction

noncomputable section

universe w v v' u u'

namespace CategoryTheory

open MonoidalCategory Limits PivotalCategory BraidedCategory
open scoped TensorProduct

section Semisimple

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The whole category is a semisimple subcategory of itself. -/
theorem ObjectProperty.isSemisimpleSubcategory_top :
    (⊤ : ObjectProperty C).IsSemisimpleSubcategory :=
  ⟨inferInstance, fun _ _ => trivial⟩

/-- A semisimple subcategory is replete (closed under isomorphisms). -/
theorem ObjectProperty.IsSemisimpleSubcategory.isClosedUnderIsomorphisms {P : ObjectProperty C}
    (h : P.IsSemisimpleSubcategory) : P.IsClosedUnderIsomorphisms :=
  haveI := h.isStableUnderRetracts
  inferInstance

/-- A semisimple subcategory contains the summands of its direct sums. -/
theorem ObjectProperty.IsSemisimpleSubcategory.prop_of_biprod_left {P : ObjectProperty C}
    (h : P.IsSemisimpleSubcategory) {X Y : C} [HasBinaryBiproduct X Y] (hXY : P (X ⊞ Y)) : P X :=
  haveI := h.isStableUnderRetracts
  ObjectProperty.IsStableUnderRetracts.of_biprod_left P hXY

end Semisimple

section Deligne

variable (k : Type w) [Field k] (K : Type u) [Category.{v} K] [Preadditive K] [Linear k K]
  (L : Type u') [Category.{v'} L] [Preadditive L] [Linear k L]

variable {k K L} in
/-- `X ⊠ Y` is simple (`End = k`) for simple `X ∈ K`, `Y ∈ L`. -/
theorem LinearTensor.isScalarSimple_mk {X : K} {Y : L} (hX : IsScalarSimple k X)
    (hY : IsScalarSimple k Y) : IsScalarSimple k (⟨X, Y⟩ : LinearTensor k K L) := by
  let eX := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 X)) hX
  let eY := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 Y)) hY
  let e : k ≃ₗ[k] (X ⟶ X) ⊗[k] (Y ⟶ Y) :=
    (TensorProduct.lid k k).symm ≪≫ₗ TensorProduct.congr eX eY
  have he : (fun c : k => c • 𝟙 (⟨X, Y⟩ : LinearTensor k K L)) = e := by
    funext c
    simp only [e, LinearEquiv.trans_apply, TensorProduct.lid_symm_apply, TensorProduct.congr_tmul]
    change c • (𝟙 X ⊗ₜ[k] 𝟙 Y) = ((1 : k) • 𝟙 X) ⊗ₜ[k] (c • 𝟙 Y)
    rw [one_smul, TensorProduct.tmul_smul]
  rw [IsScalarSimple, he]
  exact e.bijective

/-- `K ⊠ L` has all finite direct sums. -/
theorem DeligneTensor.hasFiniteBiproducts : HasFiniteBiproducts (DeligneTensor k K L) :=
  inferInstance

/-- `K ⊠ L` always has an object, the empty direct sum, also when `K` or `L` has no object (the
`F`-linear product `K ⊗_F L` then has none). -/
theorem DeligneTensor.nonempty (k : Type) [Field k] (K : Type) [Category.{0} K] [Preadditive K]
    [Linear k K] (L : Type) [Category.{0} L] [Preadditive L] [Linear k L] :
    Nonempty (DeligneTensor k K L) :=
  ⟨⟨PEmpty, PEmpty.elim⟩⟩

/-- `K ⊠ L` has formal direct sums of every length: as soon as `K` and `L` have an object it
has infinitely many objects, although `K ⊗_F L` may have a single one. -/
theorem DeligneTensor.infinite (k : Type) [Field k] (K : Type) [Category.{0} K] [Preadditive K]
    [Linear k K] (L : Type) [Category.{0} L] [Preadditive L] [Linear k L] [Nonempty K]
    [Nonempty L] : Infinite (DeligneTensor k K L) :=
  Infinite.of_injective
    (fun n : ℕ => (⟨Fin n, fun _ => ⟨Classical.arbitrary K, Classical.arbitrary L⟩⟩ :
      DeligneTensor k K L))
    fun _ _ h => fin_injective (congrArg Mat_.ι h)

end Deligne

/-- The sum completion adds no images of idempotents: for the one-object categories on the plane
`ℚ²` and on the line `ℚ`, the idempotent `pr₁ ⊗ 1` does not split, as its trace is `1` while the
identity of a family of `n` summands has trace `2n`. -/
theorem DeligneTensor.not_isIdempotentComplete :
    ¬ IsIdempotentComplete (DeligneTensor ℚ
      (InducedCategory (ModuleCat.{0} ℚ) fun _ : Unit => ModuleCat.of ℚ (ℚ × ℚ))
      (InducedCategory (ModuleCat.{0} ℚ) fun _ : Unit => ModuleCat.of ℚ ℚ)) := by
  set A := InducedCategory (ModuleCat.{0} ℚ) fun _ : Unit => ModuleCat.of ℚ (ℚ × ℚ)
  set B := InducedCategory (ModuleCat.{0} ℚ) fun _ : Unit => ModuleCat.of ℚ ℚ
  let O : LinearTensor ℚ A B := ⟨(), ()⟩
  let e : O.fst ⟶ O.fst :=
    InducedCategory.homMk (ModuleCat.ofHom ((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)))
  have he : e ≫ e = e := InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  let q : O ⟶ O := e ⊗ₜ[ℚ] 𝟙 O.snd
  have hp : LinearTensor.compₗ O O O q q = q := by
    simp [q, LinearTensor.compₗ, he]
  obtain ⟨t, hcomm, hid, hq⟩ : ∃ t : ∀ X : LinearTensor ℚ A B, (X ⟶ X) →ₗ[ℚ] ℚ,
      (∀ (X Y : LinearTensor ℚ A B) (f : X ⟶ Y) (g : Y ⟶ X),
        t X (LinearTensor.compₗ X Y X f g) = t Y (LinearTensor.compₗ Y X Y g f)) ∧
      (∀ X, t X (𝟙 X.fst ⊗ₜ[ℚ] 𝟙 X.snd) = 2) ∧ t O q = 1 := by
    let tA : ∀ a : A, (a ⟶ a) →ₗ[ℚ] ℚ := fun a =>
      { toFun := fun f => LinearMap.trace ℚ (ℚ × ℚ) f.hom.hom
        map_add' := fun _ _ => map_add (LinearMap.trace ℚ (ℚ × ℚ)) _ _
        map_smul' := fun _ _ => map_smul (LinearMap.trace ℚ (ℚ × ℚ)) _ _ }
    let tB : ∀ b : B, (b ⟶ b) →ₗ[ℚ] ℚ := fun b =>
      { toFun := fun f => LinearMap.trace ℚ ℚ f.hom.hom
        map_add' := fun _ _ => map_add (LinearMap.trace ℚ ℚ) _ _
        map_smul' := fun _ _ => map_smul (LinearMap.trace ℚ ℚ) _ _ }
    let t : ∀ X : LinearTensor ℚ A B, (X ⟶ X) →ₗ[ℚ] ℚ := fun X =>
      LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (tA X.fst) (tB X.snd)
    have ht : ∀ X a b, t X (a ⊗ₜ[ℚ] b) = tA X.fst a * tB X.snd b := fun X a b =>
      LinearMap.mul'_apply (R := ℚ) (a := tA X.fst a) (b := tB X.snd b)
    have hcomm : ∀ (X Y : LinearTensor ℚ A B) (f : X ⟶ Y) (g : Y ⟶ X),
        t X (LinearTensor.compₗ X Y X f g) = t Y (LinearTensor.compₗ Y X Y g f) := by
      intro X Y f g
      induction f using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply]
      | add f₁ f₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | tmul a b =>
        induction g using TensorProduct.induction_on with
        | zero => simp only [map_zero, LinearMap.zero_apply]
        | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
        | tmul c d =>
          simp only [LinearTensor.compₗ, TensorProduct.curry_apply, LinearMap.coe_comp,
            LinearEquiv.coe_coe, Function.comp_apply, TensorProduct.tensorTensorTensorComm_tmul,
            TensorProduct.map_tmul, TensorProduct.lift.tmul, Linear.comp_apply,
            Linear.leftComp_apply]
          exact (ht X (a ≫ c) (b ≫ d)).trans ((congrArg₂ (· * ·)
            (LinearMap.trace_mul_comm ℚ c.hom.hom a.hom.hom)
            (LinearMap.trace_mul_comm ℚ d.hom.hom b.hom.hom)).trans (ht Y (c ≫ a) (d ≫ b)).symm)
    have hA : ∀ a : A, tA a (𝟙 a) = 2 := fun a => by
      change LinearMap.trace ℚ (ℚ × ℚ) LinearMap.id = 2
      rw [LinearMap.trace_id, Module.finrank_prod, Module.finrank_self]
      norm_num
    have hB : ∀ b : B, tB b (𝟙 b) = 1 := fun b => by
      change LinearMap.trace ℚ ℚ LinearMap.id = 1
      rw [LinearMap.trace_id, Module.finrank_self]
      norm_num
    have hE : tA O.fst e = 1 := by
      change LinearMap.trace ℚ (ℚ × ℚ) ((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)) = 1
      rw [LinearMap.trace_comp_comm', LinearMap.fst_comp_inl, LinearMap.trace_id,
        Module.finrank_self, Nat.cast_one]
    refine ⟨t, hcomm, fun X => ?_, ?_⟩
    · exact (ht X (𝟙 X.fst) (𝟙 X.snd)).trans (by rw [hA, hB, mul_one])
    · exact (ht O e (𝟙 O.snd)).trans (by rw [hE, hB, one_mul])
  refine Mat_.not_isIdempotentComplete_of_trace (C := LinearTensor ℚ A B) q ?_
    (fun X => (t X).toAddMonoidHom) (fun X Y f g => ?_) (fun X => ?_) hq
  · exact hp
  · exact hcomm X Y f g
  · exact hid X


section DeligneLink

variable {k : Type w} [Field k] {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
  {L : Type u'} [Category.{v} L] [Preadditive L] [Linear k L]

/-- Link of `DeligneTensor` with `TensorCat.DeligneProduct`: the comparison functor, extended to
formal direct sums with matrices mapped entrywise, is bijective on objects and on every space of
morphisms. -/
theorem DeligneTensor.mapMat_toLinearProduct_bijective :
    Function.Bijective
        ((LinearTensor.toLinearProduct (k := k) (K := K) (L := L)).mapMat_.obj :
          DeligneTensor k K L → TensorCat.DeligneProduct k K L) ∧
      ∀ M N : DeligneTensor k K L, Function.Bijective
        ((LinearTensor.toLinearProduct (k := k) (K := K) (L := L)).mapMat_.map :
          (M ⟶ N) → _) := by
  refine ⟨⟨fun M N h => ?_, fun N => ?_⟩, fun _ _ => Function.bijective_id⟩
  · obtain ⟨ι, X⟩ := M
    obtain ⟨ι', X'⟩ := N
    simp only [Functor.mapMat_] at h
    injection h with h₁ h₂ h₃
    subst h₁
    have h₂' := eq_of_heq h₂
    subst h₂'
    have h₃' : (fun i => LinearTensor.toLinearProduct.obj (X i)) =
        fun i => LinearTensor.toLinearProduct.obj (X' i) := eq_of_heq h₃
    have : X = X' := funext fun i =>
      (LinearTensor.toLinearProduct_bijective (k := k) (K := K) (L := L)).1.1 (congrFun h₃' i)
    subst this
    rfl
  · exact ⟨⟨N.ι, fun i => ⟨(N.X i).1, (N.X i).2⟩⟩, rfl⟩

end DeligneLink

namespace DeligneVecSanity

/-- The morphisms of `Vec_ℚ` are the linear maps. -/
def homEquivRat (X Y : FGModuleCat.{0} ℚ) : (X ⟶ Y) ≃ₗ[ℚ] (X →ₗ[ℚ] Y) where
  toFun f := f.hom.hom
  invFun g := ConcreteCategory.ofHom (C := FGModuleCat.{0} ℚ) g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `ℚ² ⊠ ℚ³` as an object of `Vec_ℚ ⊠ Vec_ℚ`: the family with this single member. -/
def vecBoxFamily : DeligneTensor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
  ⟨PUnit, fun _ => LinearTensorSanity.vecBoxVec⟩

end DeligneVecSanity

/-- The family with the single member `ℚ² ⊠ ℚ³` in `Vec_ℚ ⊠ Vec_ℚ` has the endomorphisms of that
pair, a space of dimension `4 · 9 = 36`. -/
theorem DeligneTensor.vecBoxVec_end :
    Function.Bijective (fun f : DeligneVecSanity.vecBoxFamily ⟶ DeligneVecSanity.vecBoxFamily =>
        f PUnit.unit PUnit.unit) ∧
      Module.finrank ℚ (LinearTensorSanity.vecBoxVec ⟶ LinearTensorSanity.vecBoxVec) = 36 := by
  refine ⟨⟨fun f g h => Mat_.hom_ext _ _ fun i j => h, fun x => ⟨fun _ _ => x, rfl⟩⟩, ?_⟩
  rw [LinearTensorSanity.vecBoxVec_finrank_end, (DeligneVecSanity.homEquivRat _ _).finrank_eq,
    (DeligneVecSanity.homEquivRat _ _).finrank_eq, Module.finrank_linearMap, Module.finrank_linearMap,
    LinearTensorSanity.vecBoxVec_finrank_fst, LinearTensorSanity.vecBoxVec_finrank_snd]

section DeligneMonoidal

variable {k : Type w} [Field k]
  {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K]
  {L : Type u'} [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L]

/-- The tensor product of pure tensors: `(f ⊗ g) ⊗ (f' ⊗ g') = (f ⊗ f') ⊗ (g ⊗ g')`. -/
theorem LinearTensor.tmul_tensorHom_tmul {X Y X' Y' : LinearTensor k K L}
    (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd) (f' : X'.fst ⟶ Y'.fst) (g' : X'.snd ⟶ Y'.snd) :
    (f ⊗ₜ[k] g : X ⟶ Y) ⊗ₘ (f' ⊗ₜ[k] g' : X' ⟶ Y') =
      (show X ⊗ X' ⟶ Y ⊗ Y' from (f ⊗ₘ f') ⊗ₜ[k] (g ⊗ₘ g')) := by
  simp [LinearTensor.compₗ]
  exact congrArg₂ (· ⊗ₜ[k] ·) (MonoidalCategory.tensorHom_def f f').symm
    (MonoidalCategory.tensorHom_def g g').symm

/-- The comparison with `TensorCat.LinearProduct` preserves the tensor product of objects and
of morphisms, the unit, the associator and both unitors. -/
theorem LinearTensor.toLinearProduct_monoidal :
    (∀ X Y : LinearTensor k K L,
      toLinearProduct.obj (X ⊗ Y) = toLinearProduct.obj X ⊗ toLinearProduct.obj Y) ∧
    toLinearProduct.obj (𝟙_ (LinearTensor k K L)) = 𝟙_ (TensorCat.LinearProduct k K L) ∧
    (∀ {X Y X' Y' : LinearTensor k K L} (f : X ⟶ Y) (g : X' ⟶ Y'),
      toLinearProduct.map (f ⊗ₘ g) = toLinearProduct.map f ⊗ₘ toLinearProduct.map g) ∧
    (∀ X Y Z : LinearTensor k K L, toLinearProduct.map (α_ X Y Z).hom =
      (α_ (toLinearProduct.obj X) (toLinearProduct.obj Y) (toLinearProduct.obj Z)).hom) ∧
    ∀ X : LinearTensor k K L,
      toLinearProduct.map (λ_ X).hom = (λ_ (toLinearProduct.obj X)).hom ∧
        toLinearProduct.map (ρ_ X).hom = (ρ_ (toLinearProduct.obj X)).hom := by
  refine ⟨fun _ _ => rfl, rfl, fun {X Y X' Y'} f g => ?_, fun _ _ _ => rfl,
    fun _ => ⟨rfl, rfl⟩⟩
  refine TensorProduct.induction_on (motive := fun f : X ⟶ Y =>
    toLinearProduct.map (f ⊗ₘ g) = toLinearProduct.map f ⊗ₘ toLinearProduct.map g) f ?_ ?_ ?_
  · simp only [MonoidalPreadditive.zero_tensor, Functor.map_zero]
    rfl
  · intro a b
    refine TensorProduct.induction_on (motive := fun g : X' ⟶ Y' =>
      toLinearProduct.map ((a ⊗ₜ[k] b : X ⟶ Y) ⊗ₘ g) =
        toLinearProduct.map (X := X) (Y := Y) (a ⊗ₜ[k] b) ⊗ₘ toLinearProduct.map g) g ?_ ?_ ?_
    · simp only [MonoidalPreadditive.tensor_zero, Functor.map_zero]
      rfl
    · intro c d
      rw [LinearTensor.tmul_tensorHom_tmul]
      exact (TensorCat.LinearProduct.tensorHom_homMk
        (p := (X.fst, X.snd)) (q := (Y.fst, Y.snd)) (p' := (X'.fst, X'.snd))
        (q' := (Y'.fst, Y'.snd)) a b c d).symm
    · intro g g' hg hg'
      rw [MonoidalPreadditive.tensor_add, Functor.map_add, hg, hg', Functor.map_add]
      exact (MonoidalPreadditive.tensor_add (toLinearProduct.map (X := X) (Y := Y) (a ⊗ₜ[k] b))
        (toLinearProduct.map g) (toLinearProduct.map g')).symm
  · intro f f' hf hf'
    rw [MonoidalPreadditive.add_tensor, Functor.map_add, hf, hf', Functor.map_add]
    exact (MonoidalPreadditive.add_tensor (toLinearProduct.map f) (toLinearProduct.map f')
      (toLinearProduct.map g)).symm

/-- In `K ⊠ L` the tensor product distributes over the summands: the summand `(i, j)` of the
product of two families has the components `Kᵢ ⊗ K'ⱼ` and `Lᵢ ⊗ L'ⱼ`, the unit has one summand
`1 ⊠ 1`, and the product of two matrices has the entries `f i i' ⊗ g j j'`. -/
theorem DeligneTensor.tensor_distributes {M N M' N' : DeligneTensor k K L} (f : M ⟶ N)
    (g : M' ⟶ N') (p : (M ⊗ M' : DeligneTensor k K L).ι) (q : (N ⊗ N' : DeligneTensor k K L).ι) :
    (M ⊗ M' : DeligneTensor k K L).ι = (M.ι × M'.ι) ∧
    (∀ (i : M.ι) (j : M'.ι),
      ((M ⊗ M' : DeligneTensor k K L).X (i, j)).fst = (M.X i).fst ⊗ (M'.X j).fst ∧
        ((M ⊗ M' : DeligneTensor k K L).X (i, j)).snd = (M.X i).snd ⊗ (M'.X j).snd) ∧
    (𝟙_ (DeligneTensor k K L)).ι = PUnit ∧
    (∀ u, ((𝟙_ (DeligneTensor k K L)).X u).fst = 𝟙_ K ∧
      ((𝟙_ (DeligneTensor k K L)).X u).snd = 𝟙_ L) ∧
    (f ⊗ₘ g : M ⊗ M' ⟶ N ⊗ N') p q = f p.1 q.1 ⊗ₘ g p.2 q.2 :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ => ⟨rfl, rfl⟩, rfl⟩

variable [BraidedCategory K] [BraidedCategory L]

/-- The comparison with `TensorCat.LinearProduct` preserves the braiding, so that the double
braiding of `K₁ ⊠ L₁` and `K₂ ⊠ L₂` is the tensor of the two double braidings. -/
theorem LinearTensor.toLinearProduct_braiding (X Y : LinearTensor k K L) :
    toLinearProduct.map (β_ X Y).hom = (β_ (toLinearProduct.obj X) (toLinearProduct.obj Y)).hom ∧
      (β_ X Y).hom ≫ (β_ Y X).hom =
        (show X ⊗ Y ⟶ X ⊗ Y from ((β_ X.fst Y.fst).hom ≫ (β_ Y.fst X.fst).hom) ⊗ₜ[k]
          ((β_ X.snd Y.snd).hom ≫ (β_ Y.snd X.snd).hom)) :=
  ⟨rfl, LinearTensor.tmul_comp_tmul (X := X ⊗ Y) (Y := Y ⊗ X) (Z := X ⊗ Y) _ _ _ _⟩

/-- The braiding of `K ⊠ L` carries the summand `(i, j)` to the summand `(j, i)` by the braiding
of the two pairs, and has no other entry. -/
theorem DeligneTensor.braiding_entry (M N : DeligneTensor k K L) (i : M.ι) (j : N.ι) :
    (β_ M N).hom (i, j) (j, i) = (β_ (M.X i) (N.X j)).hom ∧
      ∀ q : N.ι × M.ι, q ≠ (j, i) → (β_ M N).hom (i, j) q = 0 :=
  ⟨Mat_.mono_apply_self (M := Mat_.tensorObj M N) (N := Mat_.tensorObj N M)
      (fun p => (p.2, p.1)) (fun p => (β_ (M.X p.1) (N.X p.2)).hom) (i, j),
    fun _ h => Mat_.mono_apply_of_ne (M := Mat_.tensorObj M N) (N := Mat_.tensorObj N M)
      (fun p => (p.2, p.1)) (fun p => (β_ (M.X p.1) (N.X p.2)).hom) h.symm⟩

end DeligneMonoidal

section Averaging

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsNondegenerateSpherical C k]

/-- `E_{X,Y}` fixes every morphism of `Z₁(C)` when `dim C ≠ 0`. -/
theorem Center.averagingProjection_hom (J : Finset C) (hJ : IsSimpleRepresentatives k (J : Set C))
    {X Y : Center C} (f : X ⟶ Y) (hD : ∑ a ∈ J, unitScalar C k (leftDim a) ^ 2 ≠ 0) :
    Center.averagingProjection k J hJ X Y f.f = f.f := by
  have key : ∀ a : C, (λ_ X.1).inv ≫ η_ (ᘁa) a ▷ X.1 ≫ (α_ _ _ _).hom ≫
      (ᘁa) ◁ ((X.2.β a).inv ≫ f.f ▷ a ≫ (Y.2.β a).hom) ≫ (α_ _ _ _).inv ≫
      ((ᘁa) ◁ (pivot a).hom ≫ ε_ (ᘁ(ᘁa)) (ᘁa)) ▷ Y.1 ≫ (λ_ Y.1).hom =
      unitScalar C k (leftDim a) • f.f := by
    intro a
    have h1 : η_ (ᘁa) a ≫ (ᘁa) ◁ (pivot a).hom ≫ ε_ (ᘁ(ᘁa)) (ᘁa) = leftDim a := by
      simp [leftDim, leftTrace]
    have h2 : leftDim a = unitScalar C k (leftDim a) • 𝟙 (𝟙_ C) :=
      ((unitScalar C k).symm_apply_apply (leftDim a)).symm
    rw [f.comm, Iso.inv_hom_id_assoc, associator_inv_naturality_right_assoc,
      Iso.hom_inv_id_assoc, whisker_exchange_assoc, leftUnitor_naturality,
      ← comp_whiskerRight_assoc, h1]
    conv_lhs => rw [h2]
    simp only [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Iso.inv_hom_id_assoc]
  simp only [Center.averagingProjection, LinearMap.coe_mk, AddHom.coe_mk, key, smul_smul,
    ← Finset.sum_smul, ← sq]
  rw [inv_mul_cancel₀ hD, one_smul]

/-- `E_{X,X}(1_X) = 1_X` when `dim C ≠ 0`. -/
theorem Center.averagingProjection_id (J : Finset C) (hJ : IsSimpleRepresentatives k (J : Set C))
    (X : Center C) (hD : ∑ a ∈ J, unitScalar C k (leftDim a) ^ 2 ≠ 0) :
    Center.averagingProjection k J hJ X X (𝟙 X.1) = 𝟙 X.1 := by
  simpa using Center.averagingProjection_hom k J hJ (𝟙 X) hD

/-- Degenerate case: if `∑ d_a² = 0` then `E_{X,Y} = 0` (through `0⁻¹ = 0`). -/
theorem Center.averagingProjection_eq_zero_of_sum_eq_zero (J : Finset C)
    (hJ : IsSimpleRepresentatives k (J : Set C)) (X Y : Center C)
    (hD : ∑ a ∈ J, unitScalar C k (leftDim a) ^ 2 = 0) :
    Center.averagingProjection k J hJ X Y = 0 := by
  ext t
  simp only [Center.averagingProjection, LinearMap.coe_mk, AddHom.coe_mk, hD, inv_zero, zero_smul,
    LinearMap.zero_apply]

end Averaging

section HalfBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The unit `1` carries the half-braiding `e_1(Y) = id_Y`, i.e. `λ_Y ∘ ρ_Y⁻¹`. -/
theorem HalfBraiding.exists_unit :
    ∃ e : HalfBraiding (𝟙_ C), ∀ U : C, (e.β U).hom = (λ_ U).hom ≫ (ρ_ U).inv :=
  ⟨(Center.tensorUnit : Center C).2, fun _ => rfl⟩

/-- The unit property (iv): `e_X(1) = ρ_X ≫ λ_X⁻¹` (`= id_X` in the strict picture), which
Mathlib's `HalfBraiding` omits; it follows from naturality (i), the braid relation (ii) and
invertibility (iii). -/
theorem Center.β_tensorUnit_hom (X : Center C) :
    (X.2.β (𝟙_ C)).hom = (ρ_ X.1).hom ≫ (λ_ X.1).inv := by
  have e : ((ρ_ X.1).inv ≫ (X.1 ◁ (λ_ (𝟙_ C)).inv)) ≫
      (X.1 ◁ (λ_ (𝟙_ C)).hom ≫ (X.2.β (𝟙_ C)).hom) ≫ (λ_ X.1).hom =
      ((ρ_ X.1).inv ≫ (X.1 ◁ (λ_ (𝟙_ C)).inv)) ≫
      ((X.2.β (𝟙_ C ⊗ 𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom ▷ X.1) ≫ (λ_ X.1).hom := by
    rw [X.2.naturality]
  rw [X.2.monoidal] at e
  have key : ((ρ_ X.1).inv ≫ (X.2.β (𝟙_ C)).hom ≫ (λ_ X.1).hom) ≫
      ((ρ_ X.1).inv ≫ (X.2.β (𝟙_ C)).hom ≫ (λ_ X.1).hom) =
      (ρ_ X.1).inv ≫ (X.2.β (𝟙_ C)).hom ≫ (λ_ X.1).hom := by
    refine (Eq.trans ?_ e.symm).trans ?_ <;> monoidal
  have hb : (ρ_ X.1).inv ≫ (X.2.β (𝟙_ C)).hom ≫ (λ_ X.1).hom = 𝟙 _ := by
    rw [← cancel_epi ((ρ_ X.1).inv ≫ (X.2.β (𝟙_ C)).hom ≫ (λ_ X.1).hom), key,
      Category.comp_id]
  rw [← cancel_epi (ρ_ X.1).inv, ← cancel_mono (λ_ X.1).hom]
  simpa using hb

end HalfBraiding

section KasselTuraev

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For any `ν`, the square root `θ` of an object of the square-root category is an
automorphism. -/
theorem Center.SqrtDouble.isIso_str {ν : 𝟭 (Center C) ≅ 𝟭 (Center C)}
    (A : Center.SqrtDouble ν) : IsIso A.obj.str := by
  have h : A.obj.str ≫ A.obj.str = ν.hom.app A.obj.a := A.property
  have hn : A.obj.str ≫ ν.inv.app A.obj.a = ν.inv.app A.obj.a ≫ A.obj.str :=
    ν.inv.naturality A.obj.str
  refine ⟨⟨A.obj.str ≫ ν.inv.app A.obj.a, ?_, ?_⟩⟩
  · rw [← Category.assoc, h]
    exact ν.hom_inv_id_app _
  · rw [hn, Category.assoc, h]
    exact ν.inv_hom_id_app _

/-- `ν_X` is a square root of `(ν ∘ ν)_X`: `(X, ν_X)` satisfies the square-root condition
for `ν ∘ ν`. -/
theorem Center.sqrtProperty_trans_self (ν : 𝟭 (Center C) ≅ 𝟭 (Center C))
    (X : Center C) : Center.sqrtProperty (ν ≪≫ ν) ⟨X, ν.hom.app X⟩ := by
  show ν.hom.app X ≫ ν.hom.app X = (ν ≪≫ ν).hom.app X
  rfl

end KasselTuraev

section Unitary

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

/-- `(X, e_X) ∈ Z₁*(C)` iff `e_X(Y)† = e_X(Y)⁻¹` for every `Y`. -/
theorem Center.unitary_iff (X : Center C) :
    Center.unitary C X ↔ ∀ Y : C, (X.2.β Y).hom† = (X.2.β Y).inv := by
  show (∀ Y : C, IsUnitary (X.2.β Y).hom) ↔ _
  refine forall_congr' fun Y => ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  · exact (Iso.hom_comp_eq_id _).1 h.hom_dagger_id
  · rw [h]
    exact (X.2.β Y).hom_inv_id
  · rw [h]
    exact (X.2.β Y).inv_hom_id

/-- In a dagger monoidal category the unit of `Z₁(C)` lies in `Z₁*(C)`. -/
theorem Center.unitary_tensorUnit [IsDaggerMonoidal C] : Center.unitary C (𝟙_ (Center C)) := by
  rw [Center.unitary_iff]
  intro Y
  have hl : (λ_ Y).hom† = (λ_ Y).inv := (Iso.hom_comp_eq_id _).1 IsUnitary.hom_dagger_id
  have hr : (ρ_ Y).hom† = (ρ_ Y).inv := (Iso.hom_comp_eq_id _).1 IsUnitary.hom_dagger_id
  have hr' : (ρ_ Y).inv† = (ρ_ Y).hom := by rw [← hr, DaggerCategory.dagger_dagger]
  show ((λ_ Y).hom ≫ (ρ_ Y).inv)† = (ρ_ Y).hom ≫ (λ_ Y).inv
  rw [DaggerCategory.dagger_comp, hl, hr']

end Unitary

section Embedding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- `I(X) = Ĩ(X)` in `Z₁(C)` iff `X` lies in the Müger centre. -/
theorem Center.mem_mugerCenter_iff_ofReverseBraided (X : C) :
    mugerCenter C X ↔
      ∀ Y : C, ((Center.ofReverseBraided C).obj X).2.β Y = ((Center.ofBraided C).obj X).2.β Y := by
  show (∀ Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) ↔ _
  refine forall_congr' fun Y => ?_
  change _ ↔ (β_ Y X).symm = β_ X Y
  rw [Iso.hom_comp_eq_id, Iso.ext_iff, Iso.symm_hom, ← Iso.symm_hom (β_ X Y), ← Iso.inv_eq_inv,
    Iso.symm_inv]

/-- In a symmetric category `I` and `Ĩ` give the same half-braidings. -/
theorem Center.ofReverseBraided_β_of_symmetric {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] (X Y : D) :
    ((Center.ofReverseBraided D).obj X).2.β Y = ((Center.ofBraided D).obj X).2.β Y :=
  (Center.mem_mugerCenter_iff_ofReverseBraided X).1 (fun Z => SymmetricCategory.symmetry X Z) Y

/-- `Z₂(C) = C ∩ C′`: the centralizer of everything is the Müger centre. -/
theorem BraidedCategory.centralizer_top : centralizer (⊤ : ObjectProperty C) = mugerCenter C := by
  funext X
  apply propext
  exact ⟨fun h Y => (Iso.hom_comp_eq_id _).2 ((Iso.comp_hom_eq_id _).1
      (h (show (⊤ : ObjectProperty C) Y from trivial))),
    fun h Y _ => (Iso.comp_hom_eq_id _).2 ((Iso.hom_comp_eq_id _).1 (h Y))⟩

/-- The tensor unit centralizes every subcategory. -/
theorem BraidedCategory.centralizer_tensorUnit (P : ObjectProperty C) : centralizer P (𝟙_ C) := by
  intro Y _
  simp only [braiding_tensorUnit_left, braiding_tensorUnit_right, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id]

/-- Commuting is symmetric: `A` commutes with `B` iff `B` commutes with `A`. -/
theorem BraidedCategory.isCommutingPair_comm (P Q : ObjectProperty C) :
    IsCommutingPair P Q ↔ IsCommutingPair Q P := by
  constructor <;> intro h X Y hX hY
  · exact (Iso.comp_hom_eq_id _).2 ((Iso.hom_comp_eq_id _).1 (h hY hX))
  · exact (Iso.comp_hom_eq_id _).2 ((Iso.hom_comp_eq_id _).1 (h hY hX))

/-- `A` and `B` commute iff `A ⊆ C ∩ B′`. -/
theorem BraidedCategory.isCommutingPair_iff_le_centralizer (P Q : ObjectProperty C) :
    IsCommutingPair P Q ↔ P ≤ centralizer Q :=
  ⟨fun h _ hX _ hY => h hX hY, fun h X _ hX hY => h X hX hY⟩

end Embedding

namespace PivotalCategory.IsPremodular

section Helpers

variable {C : Type u} [Category.{v} C] [Preadditive C] {k : Type w} [Field k] [Linear k C]

/-- A simple object has `𝟙 ≠ 0`. -/
private theorem id_ne_zero_of_isScalarSimple {X : C} (h : IsScalarSimple k X) : 𝟙 X ≠ 0 := by
  intro h0
  have := h.1 (a₁ := (0 : k)) (a₂ := 1) (by simp only [zero_smul, one_smul, h0])
  exact zero_ne_one this

/-- Simplicity is invariant under isomorphism. -/
private theorem isScalarSimple_of_iso {X Y : C} (e : X ≅ Y) (h : IsScalarSimple k X) :
    IsScalarSimple k Y := by
  have : (fun c : k => c • 𝟙 Y) = (e.homCongr e) ∘ fun c : k => c • 𝟙 X := by
    funext c
    simp only [Function.comp_apply, Iso.homCongr_apply, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Iso.inv_hom_id]
  rw [IsScalarSimple, this]
  exact (e.homCongr e).bijective.comp h

/-- The members of a set of simple representatives are simple. -/
private theorem isScalarSimple_of_mem {J : Set C} (hJ : IsSimpleRepresentatives k J) {a : C}
    (ha : a ∈ J) : IsScalarSimple k a := by
  have h1 : 𝟙 a ≠ 0 := fun h => hJ.1 a ha ((IsZero.iff_id_eq_zero a).2 h)
  refine ⟨fun c d hcd => ?_, fun f => ?_⟩
  · have : (c - d) • 𝟙 a = 0 := by rw [sub_smul]; exact sub_eq_zero.2 hcd
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right h1)
  · classical
    have hinj := (hJ.2.2 a a).1
    have hu : compSum k J a a (DirectSum.of _ ⟨a, ha⟩ (f ⊗ₜ 𝟙 a)) =
        compSum k J a a (DirectSum.of _ ⟨a, ha⟩ (𝟙 a ⊗ₜ f)) := by
      simp only [compSum, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof,
        TensorProduct.lift.tmul, Linear.comp_apply, Linear.leftComp_apply, Category.comp_id,
        Category.id_comp]
    have h2 : (f ⊗ₜ[k] 𝟙 a : (a ⟶ a) ⊗[k] (a ⟶ a)) = 𝟙 a ⊗ₜ f :=
      DirectSum.of_injective (β := fun b : J => (a ⟶ b.1) ⊗[k] (b.1 ⟶ a)) ⟨a, ha⟩ (hinj hu)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k h1
    let ψ := (φ (𝟙 a))⁻¹ • φ
    have hψ : ψ (𝟙 a) = 1 := by
      simp only [ψ, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφ]
    have h3 := congrArg
      ((TensorProduct.rid k (a ⟶ a)).toLinearMap ∘ₗ TensorProduct.map LinearMap.id ψ) h2
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      TensorProduct.map_tmul, LinearMap.id_coe, id_eq, TensorProduct.rid_tmul, hψ,
      one_smul] at h3
    exact ⟨ψ f, h3.symm⟩

/-- Every simple object is isomorphic to a member of a set of simple representatives. -/
private theorem exists_iso_of_isScalarSimple {J : Set C} (hJ : IsSimpleRepresentatives k J)
    {X : C} (hX : IsScalarSimple k X) : ∃ a ∈ J, Nonempty (X ≅ a) := by
  classical
  by_contra hne
  have hzero : ∀ a ∈ J, ∀ (f : X ⟶ a) (g : a ⟶ X), f ≫ g = 0 := by
    intro a ha f g
    by_contra hfg
    obtain ⟨c, hc : c • 𝟙 X = f ≫ g⟩ := hX.2 (f ≫ g)
    obtain ⟨d, hd : d • 𝟙 a = g ≫ f⟩ := (isScalarSimple_of_mem hJ ha).2 (g ≫ f)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hfg (by rw [← hc, zero_smul])
    have key : (c * c) • 𝟙 X = (d * c) • 𝟙 X := by
      calc (c * c) • 𝟙 X = (f ≫ g) ≫ (f ≫ g) := by
            rw [← hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
        _ = f ≫ (g ≫ f) ≫ g := by simp only [Category.assoc]
        _ = (d * c) • 𝟙 X := by
            rw [← hd, Linear.smul_comp, Category.id_comp, Linear.comp_smul, ← hc, smul_smul]
    have hcd : c = d := mul_right_cancel₀ hc0 (hX.1 key)
    exact hne ⟨a, ha, ⟨{
      hom := f
      inv := c⁻¹ • g
      hom_inv_id := by rw [Linear.comp_smul, ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      inv_hom_id := by
        rw [Linear.smul_comp, ← hd, ← hcd, smul_smul, inv_mul_cancel₀ hc0, one_smul] }⟩⟩
  have h0 : compSum k J X X = 0 := by
    refine DirectSum.linearMap_ext k fun a => TensorProduct.ext' fun f g => ?_
    simp only [compSum, LinearMap.coe_comp, Function.comp_apply, DirectSum.toModule_lof,
      TensorProduct.lift.tmul, Linear.comp_apply, Linear.leftComp_apply, hzero a.1 a.2 f g,
      LinearMap.zero_comp, LinearMap.zero_apply]
  obtain ⟨s, hs⟩ := (hJ.2.2 X X).2 (𝟙 X)
  rw [h0, LinearMap.zero_apply] at hs
  exact id_ne_zero_of_isScalarSimple hX hs.symm

end Helpers

section Dim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

/-- The left trace is cyclic, `tr_L(f ≫ g) = tr_L(g ≫ f)`. -/
private theorem leftTrace_comp_comm {A B : C} (f : A ⟶ B) (g : B ⟶ A) :
    leftTrace (f ≫ g) = leftTrace (g ≫ f) := by
  simp only [leftTrace]
  rw [Category.assoc, pivot_naturality g]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftAdjointMate_comp_evaluation, ← coevaluation_comp_leftAdjointMate_assoc f,
    whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← comp_leftAdjointMate,
    coevaluation_comp_leftAdjointMate_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- Dimensions are invariant under isomorphism. -/
private theorem leftDim_eq_of_iso {A B : C} (e : A ≅ B) : leftDim A = leftDim B := by
  simp only [leftDim]
  rw [← e.hom_inv_id, leftTrace_comp_comm, e.inv_hom_id]

variable [Preadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsNondegenerateSpherical C k]

/-- `End(𝟙) ≅ k` is multiplicative. -/
private theorem unitScalar_comp (f g : 𝟙_ C ⟶ 𝟙_ C) :
    unitScalar C k (f ≫ g) = unitScalar C k f * unitScalar C k g := by
  conv_lhs => rw [← (unitScalar C k).symm_apply_apply g]
  change unitScalar C k (f ≫ (unitScalar C k g • 𝟙 (𝟙_ C))) = _
  rw [Linear.comp_smul, Category.comp_id, map_smul, smul_eq_mul, mul_comm]

end Dim

end PivotalCategory.IsPremodular

namespace CenterUnitarySanity

section SemisimpleSubcategory

/-- The objects of `Mod(ℚ × ℚ) = Vec_ℚ × Vec_ℚ` supported on the first factor: the modules on
which the idempotent `(0, 1)` acts as zero (Müger's semisimple subcategory `Vec_ℚ × 0`). -/
def firstFactor : ObjectProperty (ModuleCat.{0} (ℚ × ℚ)) :=
  fun M => ∀ m : M, ((0, 1) : ℚ × ℚ) • m = 0

/-- The ideal `0 × ℚ = ((0, 1))` of `ℚ × ℚ`. -/
abbrev secondIdeal : Ideal (ℚ × ℚ) := Ideal.span {((0, 1) : ℚ × ℚ)}

/-- The simple module `(ℚ × ℚ) ⧸ (0 × ℚ) ≅ ℚ` (with `ℚ × ℚ` acting through the first
projection): the simple object of `Vec_ℚ × 0`. -/
abbrev firstLine : ModuleCat.{0} (ℚ × ℚ) := ModuleCat.of (ℚ × ℚ) ((ℚ × ℚ) ⧸ secondIdeal)

/-- `(ℚ × ℚ) ⧸ (0 × ℚ)` lies in `Vec_ℚ × 0`. -/
theorem firstFactor_firstLine : firstFactor firstLine := fun q => by
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton.2 (Dvd.intro x rfl)

/-- `Vec_ℚ × 0` is not the zero subcategory: `(ℚ × ℚ) ⧸ (0 × ℚ) ≠ 0`. -/
theorem firstLine_not_isZero : ¬ IsZero firstLine := fun h => by
  have hs : Subsingleton ((ℚ × ℚ) ⧸ secondIdeal) := ModuleCat.isZero_iff_subsingleton.1 h
  have h1 : (1 : ℚ × ℚ) ∈ secondIdeal :=
    (Submodule.Quotient.mk_eq_zero secondIdeal).1 (Subsingleton.elim _ _)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h1
  have := congrArg _root_.Prod.fst hc
  simp at this

/-- `Vec_ℚ × 0` is a proper subcategory: the regular module `ℚ × ℚ` is not supported on the
first factor (`(0, 1) • 1 = (0, 1) ≠ 0`). -/
theorem not_firstFactor_regular : ¬ firstFactor (ModuleCat.of (ℚ × ℚ) (ℚ × ℚ)) := fun h => by
  have := congrArg _root_.Prod.snd (h 1)
  simp at this

/-- `Vec_ℚ × 0 ⊂ Vec_ℚ × Vec_ℚ` (the `ℚ × ℚ`-modules on which `(0, 1)` acts as zero) is a
semisimple subcategory in Müger's sense: closed under retractions and direct sums. It is a
proper, non-zero subcategory (`firstFactor_firstLine`, `firstLine_not_isZero`,
`not_firstFactor_regular`) of a rank-2 semisimple category. -/
theorem isSemisimpleSubcategory_firstFactor : firstFactor.IsSemisimpleSubcategory where
  isStableUnderRetracts := ⟨fun {X Y} h hY m => by
    have hm : h.r.hom (h.i.hom m) = m := by
      have := congrArg (fun f : X ⟶ X => f.hom m) h.retract
      simpa only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
        LinearMap.id_apply] using this
    rw [← hm, ← map_smul, hY, map_zero]⟩
  prop_biprod {X Y} _ hX hY z := by
    have ht := congrArg (fun f : X ⊞ Y ⟶ X ⊞ Y => f.hom z) (biprod.total (X := X) (Y := Y))
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.id_apply] at ht
    have h1 : ((0, 1) : ℚ × ℚ) • (ModuleCat.Hom.hom (biprod.inl : X ⟶ X ⊞ Y))
        ((ModuleCat.Hom.hom (biprod.fst : X ⊞ Y ⟶ X)) z) = 0 := by
      rw [← map_smul, hX, map_zero]
    have h2 : ((0, 1) : ℚ × ℚ) • (ModuleCat.Hom.hom (biprod.inr : Y ⟶ X ⊞ Y))
        ((ModuleCat.Hom.hom (biprod.snd : X ⊞ Y ⟶ Y)) z) = 0 := by
      rw [← map_smul, hY, map_zero]
    rw [← ht, smul_add, h1, h2, add_zero]

/-- The modules killed by `(0, 1)` or by `(1, 0)`: the union of the two factors of
`Vec_ℚ × Vec_ℚ`, without their direct sums. -/
def eitherFactor : ObjectProperty (ModuleCat.{0} (ℚ × ℚ)) :=
  fun M => (∀ m : M, ((0, 1) : ℚ × ℚ) • m = 0) ∨ ∀ m : M, ((1, 0) : ℚ × ℚ) • m = 0

/-- The union of the two factors is closed under retractions. -/
theorem eitherFactor_isStableUnderRetracts : eitherFactor.IsStableUnderRetracts :=
  ⟨fun {X Y} h hY => by
    have key (a : ℚ × ℚ) (ha : ∀ y : Y, a • y = 0) (m : X) : a • m = 0 := by
      have := congrArg (fun f : X ⟶ X => f.hom m) h.retract
      simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply,
        LinearMap.id_apply] at this
      rw [← this, ← map_smul, ha, map_zero]
    exact hY.imp (key _) (key _)⟩

/-- The simple module `(ℚ × ℚ) ⧸ (ℚ × 0)` of the second factor. -/
abbrev secondLine : ModuleCat.{0} (ℚ × ℚ) :=
  ModuleCat.of (ℚ × ℚ) ((ℚ × ℚ) ⧸ Ideal.span {((1, 0) : ℚ × ℚ)})

/-- The union of the two factors is not a semisimple subcategory: it has both lines, but not
their sum. -/
theorem not_isSemisimpleSubcategory_eitherFactor : ¬ eitherFactor.IsSemisimpleSubcategory := by
  intro h
  have h2 : eitherFactor secondLine := Or.inr fun q => by
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_span_singleton.2 (Dvd.intro x rfl)
  rcases h.prop_biprod (Or.inl firstFactor_firstLine) h2 with h0 | h0
  · have h1 := congrArg (biprod.snd : firstLine ⊞ secondLine ⟶ secondLine).hom
      (h0 ((biprod.inr : secondLine ⟶ firstLine ⊞ secondLine).hom (Submodule.Quotient.mk 1)))
    rw [map_smul, map_zero, ← ModuleCat.comp_apply, biprod.inr_snd, ModuleCat.id_apply,
      ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    simpa using congrArg _root_.Prod.snd hc
  · have h1 := congrArg (biprod.fst : firstLine ⊞ secondLine ⟶ firstLine).hom
      (h0 ((biprod.inl : firstLine ⟶ firstLine ⊞ secondLine).hom (Submodule.Quotient.mk 1)))
    rw [map_smul, map_zero, ← ModuleCat.comp_apply, biprod.inl_fst, ModuleCat.id_apply,
      ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    simpa using congrArg _root_.Prod.fst hc

/-- The non-zero modules are closed under direct sums but not under retractions, so they do not
form a semisimple subcategory. -/
theorem not_isSemisimpleSubcategory_nonzero :
    ¬ ObjectProperty.IsSemisimpleSubcategory
      (fun X : ModuleCat.{0} (ℚ × ℚ) => ¬ IsZero X) := by
  intro h
  have := h.isStableUnderRetracts
  let Z : ModuleCat.{0} (ℚ × ℚ) := ModuleCat.of (ℚ × ℚ) PUnit
  have hs : ¬ IsZero (Z ⊞ firstLine) := fun hz =>
    firstLine_not_isZero (IsZero.of_mono (biprod.inr : firstLine ⟶ Z ⊞ firstLine) hz)
  exact ObjectProperty.IsStableUnderRetracts.of_biprod_left
    (fun X : ModuleCat.{0} (ℚ × ℚ) => ¬ IsZero X) hs
    (ModuleCat.isZero_iff_subsingleton.2 inferInstance)

/-- Over a semisimple ring, where every module is semisimple, the notion is the source's one:
closed under direct sums and under subobjects. -/
theorem isSemisimpleSubcategory_iff_of_isSemisimpleRing {R : Type} [Ring R] [IsSemisimpleRing R]
    (P : ObjectProperty (ModuleCat.{0} R)) :
    P.IsSemisimpleSubcategory ↔
      (∀ ⦃X Y : ModuleCat.{0} R⦄, P X → P Y → P (X ⊞ Y)) ∧
        ∀ ⦃X Y : ModuleCat.{0} R⦄ (f : X ⟶ Y), Mono f → P Y → P X := by
  constructor
  · refine fun h => ⟨fun X Y => h.prop_biprod, fun X Y f hf hY => ?_⟩
    obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property f.hom
      ((ModuleCat.mono_iff_injective f).1 hf) LinearMap.id
    have := h.isStableUnderRetracts
    exact ObjectProperty.prop_of_retract P
      { i := f, r := ModuleCat.ofHom r, retract := ModuleCat.hom_ext hr } hY
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun {X Y} h hY => h2 h.i inferInstance hY⟩, fun hX hY => h1 hX hY⟩

end SemisimpleSubcategory

end CenterUnitarySanity

namespace CenterUnitarySanity.VecC

section Symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Maps into the first component of an exact pairing are determined by their transposes. -/
theorem pairing_hom_ext {X Y Z : C} (p : ExactPairing X Y) {g h : Z ⟶ X}
    (w : Y ◁ g ≫ ε_ X Y = Y ◁ h ≫ ε_ X Y) : g = h := by
  let _ : HasLeftDual Y := ⟨X⟩
  have hg := tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := Y) g
  have hh := tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := Y) h
  have := hg.symm.trans ((congrArg _ w).trans hh)
  simpa using this

/-- The transpose of the inverse of the comparison of two left duals. -/
theorem leftDualIso_inv_spec {X₁ X₂ Y : C} (p₁ : ExactPairing X₁ Y) (p₂ : ExactPairing X₂ Y) :
    Y ◁ (leftDualIso p₁ p₂).inv ≫ @ExactPairing.evaluation C _ _ X₁ Y p₁ =
      @ExactPairing.evaluation C _ _ X₂ Y p₂ := by
  have := @leftAdjointMate_comp_evaluation C _ _ Y Y ⟨X₁⟩ ⟨X₂⟩ (𝟙 Y)
  rw [id_whiskerRight, Category.id_comp] at this
  exact this

/-- The transpose of the comparison of two left duals. -/
theorem leftDualIso_hom_spec {X₁ X₂ Y : C} (p₁ : ExactPairing X₁ Y) (p₂ : ExactPairing X₂ Y) :
    Y ◁ (leftDualIso p₁ p₂).hom ≫ @ExactPairing.evaluation C _ _ X₂ Y p₂ =
      @ExactPairing.evaluation C _ _ X₁ Y p₁ := by
  have := @leftAdjointMate_comp_evaluation C _ _ Y Y ⟨X₂⟩ ⟨X₁⟩ (𝟙 Y)
  rw [id_whiskerRight, Category.id_comp] at this
  exact this

section Braided

variable [BraidedCategory C] [LeftRigidCategory C]

/-- The comparison `b_A : ᘁᘁA ≅ A` of the two left duals of `ᘁA`. -/
def bIso (A : C) : (ᘁ(ᘁA) : C) ≅ A :=
  leftDualIso (inferInstance : ExactPairing (ᘁ(ᘁA) : C) (ᘁA)) (exactPairing_swap (ᘁA) A)

theorem bInv_spec (A : C) :
    (ᘁA) ◁ (bIso A).inv ≫ ε_ (ᘁ(ᘁA)) (ᘁA) = (β_ (ᘁA) A).hom ≫ ε_ (ᘁA) A :=
  leftDualIso_inv_spec (C := C) _ _

theorem bInv_naturality {A B : C} (f : A ⟶ B) :
    f ≫ (bIso B).inv = (bIso A).inv ≫ (ᘁ(ᘁf)) := by
  apply pairing_hom_ext (inferInstance : ExactPairing (ᘁ(ᘁB)) (ᘁB))
  rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, bInv_spec,
    leftAdjointMate_comp_evaluation, whisker_exchange_assoc, bInv_spec,
    BraidedCategory.braiding_naturality_left_assoc, leftAdjointMate_comp_evaluation,
    BraidedCategory.braiding_naturality_right_assoc]

end Braided

section Symmetric

variable [SymmetricCategory C]

theorem key_aux {P Q S : C} (h : P ⊗ S ⟶ 𝟙_ C) :
    (𝟙 _ ⊗≫ P ◁ (β_ Q S).hom ⊗≫ h ▷ Q ⊗≫ 𝟙 _ : (P ⊗ Q) ⊗ S ⟶ Q) =
      (β_ P Q).hom ▷ S ⊗≫ Q ◁ h ⊗≫ 𝟙 _ := by
  have e1 : h ▷ Q = (β_ (P ⊗ S) Q).hom ≫ Q ◁ h ≫ (β_ (𝟙_ C) Q).inv := by
    rw [← braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ P ◁ ((β_ Q S).hom ≫ (β_ S Q).hom) ⊗≫ (β_ P Q).hom ▷ S ⊗≫ Q ◁ h ⊗≫
        (β_ (𝟙_ C) Q).inv ⊗≫ 𝟙 _ := by
          rw [e1, braiding_tensor_left_hom]; monoidal
    _ = _ := by
      rw [SymmetricCategory.symmetry, braiding_inv_tensorUnit_left]; monoidal

theorem key {P Q R S : C} (eS : S ⊗ P ⟶ 𝟙_ C) (eR : R ⊗ Q ⟶ 𝟙_ C) :
    (β_ (P ⊗ Q) (R ⊗ S)).hom ≫ (𝟙 _ ⊗≫ R ◁ (eS ▷ Q) ⊗≫ eR) =
      𝟙 _ ⊗≫ P ◁ (((β_ Q R).hom ≫ eR) ▷ S) ⊗≫ ((β_ P S).hom ≫ eS) := by
  calc _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫
        ((P ⊗ R) ◁ (β_ Q S).hom ≫ (β_ P R).hom ▷ (S ⊗ Q)) ⊗≫ R ◁ (β_ P S).hom ▷ Q ⊗≫
          R ◁ eS ▷ Q ⊗≫ eR := by
          rw [braiding_tensor_left_hom, braiding_tensor_right_hom, braiding_tensor_right_hom]
          monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫
        ((β_ P R).hom ▷ (Q ⊗ S) ≫ (R ⊗ P) ◁ (β_ Q S).hom) ⊗≫ R ◁ (β_ P S).hom ▷ Q ⊗≫
          R ◁ eS ▷ Q ⊗≫ eR := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ (β_ P R).hom ▷ (Q ⊗ S) ⊗≫
          R ◁ (𝟙 _ ⊗≫ P ◁ (β_ Q S).hom ⊗≫ ((β_ P S).hom ≫ eS) ▷ Q ⊗≫ 𝟙 _ :
            (P ⊗ Q) ⊗ S ⟶ Q) ⊗≫
          eR := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ (β_ P R).hom ▷ (Q ⊗ S) ⊗≫
          R ◁ ((β_ P Q).hom ▷ S ⊗≫ Q ◁ ((β_ P S).hom ≫ eS) ⊗≫ 𝟙 _ : (P ⊗ Q) ⊗ S ⟶ Q) ⊗≫
          eR := by
          rw [key_aux]
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ (β_ P R).hom ▷ (Q ⊗ S) ⊗≫ R ◁ (β_ P Q).hom ▷ S ⊗≫
          ((R ⊗ Q) ◁ ((β_ P S).hom ≫ eS) ≫ eR ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ (β_ P R).hom ▷ (Q ⊗ S) ⊗≫ R ◁ (β_ P Q).hom ▷ S ⊗≫
          (eR ▷ (P ⊗ S) ≫ 𝟙_ C ◁ ((β_ P S).hom ≫ eS)) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ (((β_ P (R ⊗ Q)).hom ≫ eR ▷ P) ▷ S) ⊗≫
          ((β_ P S).hom ≫ eS) := by rw [braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ ((P ◁ eR ≫ (β_ P (𝟙_ C)).hom) ▷ S) ⊗≫
          ((β_ P S).hom ≫ eS) := by rw [braiding_naturality_right]
    _ = _ := by rw [braiding_tensorUnit_right]; monoidal
variable [LeftRigidCategory C]

/-- The coevaluation side of `b`: `η_{ᘁᘁA} ≫ (b ▷ ᘁA) = η_{ᘁA} ≫ β⁻¹`. -/
theorem coev_bHom (A : C) :
    η_ (ᘁ(ᘁA)) (ᘁA) ≫ (bIso A).hom ▷ (ᘁA) = η_ (ᘁA) A ≫ (β_ A (ᘁA)).inv := by
  have := @coevaluation_comp_leftAdjointMate C _ _ (ᘁA) (ᘁA)
    (@HasLeftDual.mk C _ _ (ᘁA) A (exactPairing_swap (ᘁA) A)) inferInstance (𝟙 _)
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id] at this
  exact this

end Symmetric

end Symm

/-- `Vec_ℂ`: finite-dimensional complex vector spaces. -/
abbrev Vec : Type 1 := FGModuleCat.{0} ℂ

/-- Morphisms of `Vec` are the linear maps. -/
def homEquiv (X Y : Vec) : (X ⟶ Y) ≃ₗ[ℂ] (X →ₗ[ℂ] Y) where
  toFun f := f.hom.hom
  invFun g := ConcreteCategory.ofHom (C := Vec) g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem ev_swap_apply (A : Vec) (x : A) (φ : Module.Dual ℂ A) :
    ((β_ (Aᘁ) A).inv ≫ ε_ A Aᘁ).hom.hom (x ⊗ₜ[ℂ] φ) = φ x := rfl

theorem whiskerRight_apply {A B : Vec} (f : A ⟶ B) (C : Vec) (x : A) (y : C) :
    (f ▷ C).hom.hom (x ⊗ₜ[ℂ] y) = f.hom.hom x ⊗ₜ[ℂ] y := rfl

theorem finrank_unit : Module.finrank ℂ (𝟙_ Vec) = 1 := Module.finrank_self ℂ

theorem id_unit_ne_zero : 𝟙 (𝟙_ Vec) ≠ 0 := fun h => by
  have := congrArg (fun g : 𝟙_ Vec ⟶ 𝟙_ Vec => g.hom.hom (1 : ℂ)) h
  exact one_ne_zero (show (1 : ℂ) = 0 from this)

theorem smul_id_unit_eq_zero {c : ℂ} : c • 𝟙 (𝟙_ Vec) = 0 ↔ c = 0 :=
  smul_eq_zero.trans (or_iff_left id_unit_ne_zero)

theorem bijective_smul_id_unit : Function.Bijective fun c : ℂ => c • 𝟙 (𝟙_ Vec) := by
  refine ⟨fun a b h => ?_, fun g => ⟨g.hom.hom (1 : ℂ), ?_⟩⟩
  · have := congrArg (fun g : 𝟙_ Vec ⟶ 𝟙_ Vec => g.hom.hom (1 : ℂ)) h
    change a • (1 : ℂ) = b • (1 : ℂ) at this
    simpa using this
  · ext1
    refine LinearMap.ext_ring ?_
    change g.hom.hom (1 : ℂ) • (1 : ℂ) = g.hom.hom (1 : ℂ)
    simp

theorem exists_trace_ne_zero {V W : Vec} (f : V →ₗ[ℂ] W) (hf : f ≠ 0) :
    ∃ g : W →ₗ[ℂ] V, LinearMap.trace ℂ V (g ∘ₗ f) ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LinearMap.ext h)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ W, φ (f v) ≠ 0 := by
    by_contra h
    push Not at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ (f v)).1 h)
  refine ⟨φ.smulRight v, ?_⟩
  have : (φ.smulRight v) ∘ₗ f = (φ ∘ₗ f).smulRight v := LinearMap.ext fun _ => rfl
  rw [this, LinearMap.trace_smulRight]
  exact hφ

theorem finrank_hom (X Y : Vec) :
    Module.finrank ℂ (X ⟶ Y) = Module.finrank ℂ X * Module.finrank ℂ Y := by
  rw [(homEquiv X Y).finrank_eq, Module.finrank_linearMap]

/-- A linear isomorphism as an isomorphism of `Vec`. -/
def isoOfLinearEquiv {X Y : Vec} (e : X ≃ₗ[ℂ] Y) : X ≅ Y where
  hom := (homEquiv X Y).symm e.toLinearMap
  inv := (homEquiv Y X).symm e.symm.toLinearMap
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext x; exact e.apply_symm_apply x

theorem finrank_eq_of_iso {X Y : Vec} (e : X ≅ Y) :
    Module.finrank ℂ X = Module.finrank ℂ Y :=
  (FGModuleCat.isoToLinearEquiv e).finrank_eq

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [LeftRigidCategory C]

variable (C) in
/-- In a symmetric left rigid category, `i_A = b_A⁻¹` is a pivotal structure. -/
@[reducible] def pivotalOfSymmetric : PivotalCategory C where
  pivot A := (bIso A).symm
  pivot_naturality f := bInv_naturality f
  pivot_tensor A B := by
    apply pairing_hom_ext (inferInstance : ExactPairing (ᘁ(ᘁ(A ⊗ B))) (ᘁ(A ⊗ B)))
    have hL := leftDualIso_hom_spec (inferInstance : ExactPairing (ᘁ(A ⊗ B)) (A ⊗ B))
      (ExactPairing.tensor (X₁ := (ᘁB : C)) (Y₁ := B) (X₂ := (ᘁA : C)) (Y₂ := A))
    have hD := leftDualIso_inv_spec
      (inferInstance : ExactPairing (ᘁ((ᘁB : C) ⊗ (ᘁA : C)) : C) ((ᘁB : C) ⊗ (ᘁA : C)))
      (ExactPairing.tensor (X₁ := (ᘁ(ᘁA) : C)) (Y₁ := (ᘁA : C)) (X₂ := (ᘁ(ᘁB) : C))
        (Y₂ := (ᘁB : C)))
    rw [ExactPairing.tensor_evaluation] at hL hD
    simp only [Iso.symm_hom, whiskerLeft_comp, Category.assoc]
    rw [bInv_spec, leftAdjointMate_comp_evaluation, whisker_exchange_assoc,
      whisker_exchange_assoc]
    erw [hD]
    rw [← hL, ← braiding_naturality_left_assoc, key]
    congr 1
    rw [← bInv_spec A, ← bInv_spec B, MonoidalCategory.tensorHom_def]
    symm
    calc _ = 𝟙 _ ⊗≫ (ᘁB : C) ◁ ((ᘁA : C) ◁ (bIso A).inv) ▷ B ⊗≫
          (ᘁB : C) ◁ (((ᘁA : C) ⊗ (ᘁ(ᘁA) : C)) ◁ (bIso B).inv ≫
            ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ (ᘁ(ᘁB) : C)) ⊗≫ ε_ (ᘁ(ᘁB) : C) (ᘁB : C) := by
          monoidal
      _ = 𝟙 _ ⊗≫ (ᘁB : C) ◁ ((ᘁA : C) ◁ (bIso A).inv) ▷ B ⊗≫
          (ᘁB : C) ◁ (ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ B ≫ 𝟙_ C ◁ (bIso B).inv) ⊗≫
            ε_ (ᘁ(ᘁB) : C) (ᘁB : C) := by rw [whisker_exchange]
      _ = _ := by monoidal

/-- The left trace in a symmetric category with `i = b⁻¹`. -/
theorem leftTrace_eq {A : C} (f : A ⟶ A) :
    @leftTrace C _ _ _ (pivotalOfSymmetric C) A f =
      η_ (ᘁA) A ≫ (ᘁA) ◁ f ≫ (β_ (ᘁA) A).hom ≫ ε_ (ᘁA) A := by
  have e : (@pivot C _ _ _ (pivotalOfSymmetric C) A).hom = (bIso A).inv := rfl
  simp only [leftTrace, e, whiskerLeft_comp, Category.assoc]
  rw [bInv_spec]

/-- The right trace in a symmetric category with `i = b⁻¹`. -/
theorem rightTrace_eq {A : C} (f : A ⟶ A) :
    @rightTrace C _ _ _ (pivotalOfSymmetric C) A f =
      η_ (ᘁA) A ≫ (β_ A (ᘁA)).inv ≫ f ▷ (ᘁA) ≫ ε_ (ᘁA) A := by
  have e : (@pivot C _ _ _ (pivotalOfSymmetric C) A).inv = (bIso A).hom := rfl
  simp only [rightTrace, e, comp_whiskerRight]
  rw [← Category.assoc, ← Category.assoc, coev_bHom, Category.assoc, Category.assoc]

/-- `i = b⁻¹` is spherical in a symmetric left rigid category. -/
theorem isSpherical_pivotalOfSymmetric : @PivotalCategory.IsSpherical C _ _ _ (pivotalOfSymmetric C) :=
  @PivotalCategory.IsSpherical.mk C _ _ _ (pivotalOfSymmetric C) fun f => by
    rw [leftTrace_eq, rightTrace_eq, ← SymmetricCategory.braiding_swap_eq_inv_braiding,
      braiding_naturality_right_assoc]

end Pivotal

scoped instance : LeftRigidCategory Vec := leftRigidCategoryOfRightRigidCategory

scoped instance : PivotalCategory Vec := pivotalOfSymmetric Vec

example : ∀ A : Vec, (ᘁA : Vec) = Aᘁ := fun _ => rfl

/-- The left trace of `Vec_ℂ` is the linear trace. -/
theorem leftTrace_vec {A : Vec} (f : A ⟶ A) :
    leftTrace f = LinearMap.trace ℂ A f.hom.hom • 𝟙 (𝟙_ Vec) := by
  rw [leftTrace_eq]
  have e : η_ (ᘁA) A ≫ (ᘁA) ◁ f ≫ (β_ (ᘁA) A).hom ≫ ε_ (ᘁA) A =
      η_ A Aᘁ ≫ f ▷ Aᘁ ≫ (β_ (Aᘁ) A).inv ≫ ε_ A Aᘁ := by
    change η_ A Aᘁ ≫ (β_ (Aᘁ) A).inv ≫ (Aᘁ) ◁ f ≫ (β_ (Aᘁ) A).hom ≫ (β_ A (Aᘁ)).hom ≫
      ε_ A Aᘁ = _
    rw [SymmetricCategory.symmetry_assoc, ← braiding_inv_naturality_left_assoc]
  rw [e]
  ext1
  refine LinearMap.ext_ring ?_
  let b := Module.Basis.ofVectorSpace ℂ A
  have hc : (η_ A Aᘁ).hom.hom (1 : ℂ) = ∑ i, b i ⊗ₜ[ℂ] b.coord i :=
    FGModuleCat.FGModuleCatCoevaluation_apply_one ℂ A
  let L : TensorProduct ℂ A (Module.Dual ℂ A) →ₗ[ℂ] ℂ :=
    (f ▷ Aᘁ ≫ (β_ (Aᘁ) A).inv ≫ ε_ A Aᘁ).hom.hom
  have hL : ∀ (x : A) (φ : Module.Dual ℂ A), L (x ⊗ₜ[ℂ] φ) = φ (f.hom.hom x) :=
    fun _ _ => rfl
  change L ((η_ A Aᘁ).hom.hom (1 : ℂ)) = LinearMap.trace ℂ A f.hom.hom • (1 : ℂ)
  rw [hc, map_sum]
  simp only [hL]
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp [Matrix.trace, LinearMap.toMatrix_apply, b]

/-- The left dimension of `A` is `dim A`. -/
theorem leftDim_vec (A : Vec) : leftDim A = (Module.finrank ℂ A : ℂ) • 𝟙 (𝟙_ Vec) := by
  rw [leftDim, leftTrace_vec, FGModuleCat.hom_hom_id, LinearMap.trace_id]

theorem tracePairing_vec {A B : Vec} (f : A ⟶ B) (g : B ⟶ A) :
    tracePairing ℂ A B f g = LinearMap.trace ℂ A (g.hom.hom ∘ₗ f.hom.hom) • 𝟙 (𝟙_ Vec) :=
  leftTrace_vec (f ≫ g)

theorem nondegenerate_vec (A B : Vec) : (tracePairing ℂ A B).Nondegenerate := by
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · by_contra h0
    have hne : f.hom.hom ≠ 0 := fun h => h0 ((homEquiv A B).map_eq_zero_iff.1 h)
    obtain ⟨g, hg⟩ := exists_trace_ne_zero _ hne
    have := hf ((homEquiv B A).symm g)
    rw [tracePairing_vec, smul_id_unit_eq_zero] at this
    exact hg this
  · by_contra h0
    have hne : g.hom.hom ≠ 0 := fun h => h0 ((homEquiv B A).map_eq_zero_iff.1 h)
    obtain ⟨f, hf⟩ := exists_trace_ne_zero _ hne
    have := hg ((homEquiv A B).symm f)
    rw [tracePairing_vec, smul_id_unit_eq_zero, LinearMap.trace_comp_comm'] at this
    exact hf this
/-- The scalar-simple objects of `Vec_ℂ` are the lines. -/
theorem isScalarSimple_iff (X : Vec) : IsScalarSimple ℂ X ↔ Module.finrank ℂ X = 1 := by
  constructor
  · intro h
    let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ (X ⟶ X) (𝟙 X)) h
    have h1 := e.finrank_eq
    rw [Module.finrank_self, finrank_hom] at h1
    exact Nat.eq_one_of_mul_eq_one_right h1.symm
  · intro h
    have hid : 𝟙 X ≠ 0 := fun h0 => by
      have : Nontrivial X := Module.nontrivial_of_finrank_eq_succ h
      obtain ⟨x, hx⟩ := exists_ne (0 : X)
      exact hx (congrArg (fun g : X ⟶ X => g.hom.hom x) h0)
    have hinj : Function.Injective (LinearMap.toSpanSingleton ℂ (X ⟶ X) (𝟙 X)) := by
      intro a b hab
      have : (a - b) • 𝟙 X = 0 := by
        rw [sub_smul]; exact sub_eq_zero.2 hab
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hid)
    refine ⟨hinj, ?_⟩
    have hr : Module.finrank ℂ ℂ = Module.finrank ℂ (X ⟶ X) := by
      rw [Module.finrank_self, finrank_hom, h]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).1 hinj

/-- A line is isomorphic to the unit. -/
def isoUnitOfFinrank {X : Vec} (h : Module.finrank ℂ X = 1) : X ≅ 𝟙_ Vec :=
  isoOfLinearEquiv (LinearEquiv.ofFinrankEq X (𝟙_ Vec) (h.trans finrank_unit.symm))

theorem compSum_unit_surjective (X Y : Vec) :
    Function.Surjective (compSum ℂ ({𝟙_ Vec} : Set Vec) X Y) := by
  classical
  intro h
  let b := Module.Basis.ofVectorSpace ℂ X
  let a : ({𝟙_ Vec} : Set Vec) := ⟨𝟙_ Vec, rfl⟩
  let φ : _ → (X ⟶ 𝟙_ Vec) := fun i => (homEquiv X (𝟙_ Vec)).symm (b.coord i)
  let y : _ → (𝟙_ Vec ⟶ Y) := fun i =>
    (homEquiv (𝟙_ Vec) Y).symm (LinearMap.toSpanSingleton ℂ Y (h.hom.hom (b i)))
  refine ⟨∑ i, DirectSum.lof ℂ _ (fun a : ({𝟙_ Vec} : Set Vec) =>
    TensorProduct ℂ (X ⟶ a.1) (a.1 ⟶ Y)) a (φ i ⊗ₜ[ℂ] y i), ?_⟩
  rw [map_sum]
  simp only [compSum, DirectSum.toModule_lof, TensorProduct.lift.tmul]
  apply (homEquiv X Y).injective
  rw [map_sum]
  refine b.ext fun j => ?_
  rw [LinearMap.sum_apply]
  change ∑ i, (y i).hom.hom ((φ i).hom.hom (b j)) = h.hom.hom (b j)
  change ∑ i, b.coord i (b j) • h.hom.hom (b i) = h.hom.hom (b j)
  simp [Module.Basis.coord_apply, Finsupp.single_apply]

theorem compSum_unit_bijective (X Y : Vec) :
    Function.Bijective (compSum ℂ ({𝟙_ Vec} : Set Vec) X Y) := by
  classical
  refine ⟨?_, compSum_unit_surjective X Y⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2
    (compSum_unit_surjective X Y)
  rw [Module.finrank_directSum, finrank_hom]
  simp [Module.finrank_tensorProduct, finrank_hom, finrank_unit]

theorem isSimpleRepresentatives_unit : IsSimpleRepresentatives ℂ ({𝟙_ Vec} : Set Vec) := by
  refine ⟨?_, Set.pairwise_singleton _ _, compSum_unit_bijective⟩
  rintro a rfl h
  exact id_unit_ne_zero (h.eq_of_src _ _)

/-- The scalar-simple isomorphism classes of `Vec_ℂ`. -/
abbrev SimpleClasses : Type 1 :=
  {x : _root_.Quotient (isIsomorphicSetoid Vec) // IsScalarSimple ℂ x.out}

theorem out_unit_finrank :
    Module.finrank ℂ (_root_.Quotient.mk (isIsomorphicSetoid Vec) (𝟙_ Vec)).out = 1 := by
  obtain ⟨e⟩ := _root_.Quotient.mk_out (s := isIsomorphicSetoid Vec) (𝟙_ Vec)
  exact (finrank_eq_of_iso e).trans finrank_unit

scoped instance : Unique SimpleClasses where
  default := ⟨_root_.Quotient.mk _ (𝟙_ Vec), (isScalarSimple_iff _).2 out_unit_finrank⟩
  uniq x := by
    apply Subtype.ext
    rw [← _root_.Quotient.out_eq x.1]
    refine _root_.Quotient.sound ⟨?_⟩
    exact isoUnitOfFinrank ((isScalarSimple_iff _).1 x.2)

theorem globalDim_vec :
    (∑ᶠ x : SimpleClasses, leftDim x.1.out ≫ leftDim x.1.out) = 𝟙 (𝟙_ Vec) := by
  rw [finsum_unique, leftDim_vec, (isScalarSimple_iff _).1 (default : SimpleClasses).2]
  simp

/-- The model is not trivial: `ℂ²` has dimension `2` and is not simple. -/
theorem leftDim_two :
    leftDim (FGModuleCat.of ℂ (Fin 2 → ℂ)) = (2 : ℂ) • 𝟙 (𝟙_ Vec) ∧
      ¬ IsScalarSimple ℂ (FGModuleCat.of ℂ (Fin 2 → ℂ)) := by
  have h : Module.finrank ℂ (FGModuleCat.of ℂ (Fin 2 → ℂ)) = 2 := Module.finrank_fin_fun ℂ
  refine ⟨by rw [leftDim_vec, h]; norm_num, fun hs => ?_⟩
  rw [isScalarSimple_iff, h] at hs
  exact absurd hs (by decide)

end CenterUnitarySanity.VecC

namespace CenterUnitarySanity.RepZ2

open CenterUnitarySanity.VecC (pivotalOfSymmetric isSpherical_pivotalOfSymmetric leftTrace_eq
  exists_trace_ne_zero)

/-- `ℤ/2`, multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- `Rep(ℤ/2)` over `ℂ`. -/
abbrev Rep2 : Type 1 := FDRep ℂ Z2

/-- The generator of `ℤ/2`. -/
abbrev g0 : Z2 := Multiplicative.ofAdd 1

theorem z2_cases (g : Z2) : g = 1 ∨ g = g0 := by revert g; decide

theorem g0_mul_g0 : g0 * g0 = 1 := by decide

theorem g0_ne_one : g0 ≠ 1 := by decide

/-- The functor `Action V G ⥤ (SingleObj G ⥤ V)` along which Mathlib transports duals. -/
abbrev FF := (Action.functorCategoryEquivalence (FGModuleCat ℂ) Z2).functor

/-- The right-dual evaluation of `Rep(ℤ/2)` is `φ ⊗ x ↦ φ x`. -/
theorem ev_apply (X : Rep2) (x : X) (φ : Module.Dual ℂ X) :
    (ε_ X Xᘁ).hom.hom.hom (φ ⊗ₜ[ℂ] x) = φ x := by
  have e1 : (ε_ X Xᘁ).hom = (FF.map (ε_ X Xᘁ)).app (SingleObj.star _) := rfl
  rw [e1]
  change ((FF.map (FF.preimage _)).app _).hom.hom _ = _
  rw [Functor.map_preimage]
  rfl

/-- The right-dual coevaluation of `Rep(ℤ/2)` is that of the underlying vector space. -/
theorem coev_hom (X : Rep2) : (η_ X Xᘁ).hom = η_ X.V X.Vᘁ := by
  have e1 : (η_ X Xᘁ).hom = (FF.map (η_ X Xᘁ)).app (SingleObj.star _) := rfl
  rw [e1]
  change (FF.map (FF.preimage _)).app _ = _
  rw [Functor.map_preimage]
  refine (NatTrans.comp_app _ _ _).trans ?_
  refine (congrArg _ (NatTrans.comp_app _ _ _)).trans ?_
  refine (Category.id_comp _).trans ?_
  refine (Category.comp_id _).trans ?_
  refine (NatTrans.comp_app _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (?_ : _ = 𝟙 _)).trans (Category.comp_id _)
  have hinv := Iso.inv_ext (f := (Action.functorCategoryEquivalence (FGModuleCat ℂ)
    Z2).toAdjunction.toEquivalence.counitIso.app ((FF.obj X)ᘁ)) (g := 𝟙 _) rfl
  erw [hinv, MonoidalCategory.whiskerLeft_id]
  rfl

scoped instance : LeftRigidCategory Rep2 := leftRigidCategoryOfRightRigidCategory

scoped instance : PivotalCategory Rep2 := pivotalOfSymmetric Rep2

theorem hom_ext' {X Y : Rep2} {f g : X ⟶ Y} (h : ∀ x, f.hom.hom.hom x = g.hom.hom.hom x) :
    f = g := by
  apply Action.Hom.ext
  ext x
  exact h x

/-- The left trace of `Rep(ℤ/2)` is the linear trace. -/
theorem leftTrace_rep {A : Rep2} (f : A ⟶ A) :
    leftTrace f = LinearMap.trace ℂ A f.hom.hom.hom • 𝟙 (𝟙_ Rep2) := by
  rw [leftTrace_eq]
  have e : η_ (ᘁA) A ≫ (ᘁA) ◁ f ≫ (β_ (ᘁA) A).hom ≫ ε_ (ᘁA) A =
      η_ A Aᘁ ≫ f ▷ Aᘁ ≫ (β_ (Aᘁ) A).inv ≫ ε_ A Aᘁ := by
    change η_ A Aᘁ ≫ (β_ (Aᘁ) A).inv ≫ (Aᘁ) ◁ f ≫ (β_ (Aᘁ) A).hom ≫ (β_ A (Aᘁ)).hom ≫
      ε_ A Aᘁ = _
    rw [SymmetricCategory.symmetry_assoc, ← braiding_inv_naturality_left_assoc]
  rw [e]
  refine hom_ext' fun (t : ℂ) => ?_
  let b := Module.Basis.ofVectorSpace ℂ A
  have hc : (η_ A Aᘁ).hom.hom.hom (1 : ℂ) = ∑ i, b i ⊗ₜ[ℂ] b.coord i := by
    rw [coev_hom]
    exact FGModuleCat.FGModuleCatCoevaluation_apply_one ℂ A.V
  let L : TensorProduct ℂ A (Module.Dual ℂ A) →ₗ[ℂ] ℂ :=
    (f ▷ Aᘁ ≫ (β_ (Aᘁ) A).inv ≫ ε_ A Aᘁ).hom.hom.hom
  have hL : ∀ (x : A) (φ : Module.Dual ℂ A), L (x ⊗ₜ[ℂ] φ) = φ (f.hom.hom.hom x) :=
    fun x φ => ev_apply A (f.hom.hom.hom x) φ
  have key : L ((η_ A Aᘁ).hom.hom.hom (1 : ℂ)) = LinearMap.trace ℂ A f.hom.hom.hom := by
    rw [hc, map_sum]
    simp only [hL]
    classical
    rw [LinearMap.trace_eq_matrix_trace ℂ b]
    simp [Matrix.trace, LinearMap.toMatrix_apply, b]
  change L ((η_ A Aᘁ).hom.hom.hom t) = LinearMap.trace ℂ A f.hom.hom.hom • t
  calc L ((η_ A Aᘁ).hom.hom.hom t) = L ((η_ A Aᘁ).hom.hom.hom (t • (1 : ℂ))) := by
        rw [smul_eq_mul, mul_one]
    _ = t • L ((η_ A Aᘁ).hom.hom.hom (1 : ℂ)) := by
        rw [map_smul]; exact L.map_smul _ _
    _ = _ := by rw [key, smul_eq_mul, smul_eq_mul, mul_comm]

theorem comm_apply {X Y : Rep2} (f : X ⟶ Y) (g : Z2) (x : X) :
    f.hom.hom.hom (X.ρ g x) = Y.ρ g (f.hom.hom.hom x) :=
  congrArg (fun m => m.hom.hom x) (f.comm g)

theorem rho_g0_g0 (X : Rep2) (x : X) : X.ρ g0 (X.ρ g0 x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, g0_mul_g0, map_one, Module.End.one_apply]

/-- An equivariant linear map (for the generator) as a morphism of `Rep(ℤ/2)`. -/
def mkHom {X Y : Rep2} (h : X →ₗ[ℂ] Y) (hc : ∀ x, h (X.ρ g0 x) = Y.ρ g0 (h x)) : X ⟶ Y where
  hom := FGModuleCat.ofHom h
  comm g := by
    ext x
    change h (X.ρ g x) = Y.ρ g (h x)
    rcases z2_cases g with rfl | rfl
    · simp
    · exact hc x

@[simp] theorem mkHom_apply {X Y : Rep2} (h : X →ₗ[ℂ] Y) (hc) (x : X) :
    (mkHom h hc).hom.hom.hom x = h x := rfl

/-- The one-dimensional representation with character `χ`. -/
abbrev line (χ : Z2 →* ℂ) : Rep2 := FDRep.of ((Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp χ)

theorem line_ρ (χ : Z2 →* ℂ) (g : Z2) (t : ℂ) : (line χ).ρ g t = χ g * t := rfl

/-- The sign character of `ℤ/2`. -/
def sgnChar : Z2 →* ℂ where
  toFun g := if g = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
      simp [g0_mul_g0]

theorem sgnChar_g0 : sgnChar g0 = -1 :=
  show (if g0 = 1 then (1 : ℂ) else -1) = -1 from if_neg g0_ne_one

/-- The trivial representation. -/
abbrev triv : Rep2 := line 1

/-- The sign representation. -/
abbrev sgn : Rep2 := line sgnChar

/-- The projection `(1 + s g)/2` of `X`. -/
def proj (X : Rep2) (s : ℂ) : X →ₗ[ℂ] X := (1 / 2 : ℂ) • (LinearMap.id + s • X.ρ g0)

theorem proj_apply (X : Rep2) (s : ℂ) (x : X) :
    proj X s x = (1 / 2 : ℂ) • (x + s • X.ρ g0 x) := rfl

theorem proj_rho {X : Rep2} {s : ℂ} (hs : s * s = 1) (x : X) :
    proj X s (X.ρ g0 x) = s • proj X s x := by
  rw [proj_apply, proj_apply, rho_g0_g0, smul_comm s, smul_add s, smul_smul s s, hs, one_smul,
    add_comm]

theorem rho_proj {X : Rep2} {s : ℂ} (x : X) :
    X.ρ g0 (proj X s x) = proj X s (X.ρ g0 x) := by
  simp only [proj_apply, map_smul, map_add, rho_g0_g0]

theorem proj_proj {X : Rep2} {s : ℂ} (hs : s * s = 1) (x : X) :
    proj X s (proj X s x) = proj X s x := by
  rw [proj_apply X s (proj X s x), rho_proj, proj_rho hs, smul_smul, hs, one_smul,
    ← two_smul ℂ, smul_smul]
  norm_num

theorem proj_add_proj (X : Rep2) (x : X) : proj X 1 x + proj X (-1) x = x := by
  simp only [proj_apply, one_smul, neg_smul, ← smul_add]
  rw [show x + X.ρ g0 x + (x + -X.ρ g0 x) = (2 : ℂ) • x by rw [two_smul]; abel, smul_smul]
  norm_num

/-- The equivariant projection `(1 + s g)/2 : X ⟶ X`. -/
def projHom (X : Rep2) (s : ℂ) : X ⟶ X := mkHom (proj X s) fun _ => (rho_proj _).symm

theorem map_rho_line {X : Rep2} {χ : Z2 →* ℂ} (f : X ⟶ line χ) (x : X) :
    f.hom.hom.hom (X.ρ g0 x) = χ g0 * f.hom.hom.hom x := comm_apply f g0 x

theorem map_proj_line {X : Rep2} {χ : Z2 →* ℂ} (f : X ⟶ line χ) (t : ℂ) (x : X) :
    f.hom.hom.hom (proj X t x) = (1 / 2 : ℂ) * (1 + t * χ g0) * f.hom.hom.hom x := by
  rw [proj_apply, map_smul, map_add, map_smul, map_rho_line]
  simp only [smul_eq_mul]; ring

theorem projHom_comp_self {X : Rep2} {χ : Z2 →* ℂ} (hχ : χ g0 * χ g0 = 1) (f : X ⟶ line χ) :
    projHom X (χ g0) ≫ f = f := by
  refine hom_ext' fun x => ?_
  change f.hom.hom.hom (proj X (χ g0) x) = _
  rw [map_proj_line, hχ]; ring

theorem projHom_comp_neg {X : Rep2} {χ : Z2 →* ℂ} (hχ : χ g0 * χ g0 = 1) (f : X ⟶ line χ) :
    projHom X (-χ g0) ≫ f = 0 := by
  refine hom_ext' fun x => ?_
  change f.hom.hom.hom (proj X (-χ g0) x) = 0
  rw [map_proj_line, neg_mul, hχ]; ring

theorem one_g0 : (1 : Z2 →* ℂ) g0 * (1 : Z2 →* ℂ) g0 = 1 := by simp

theorem sgn_g0 : sgnChar g0 * sgnChar g0 = 1 := by rw [sgnChar_g0]; ring

/-- Evaluation at a vector, as an additive map on morphisms. -/
def evalAt {X Y : Rep2} (x : X) : (X ⟶ Y) →+ Y where
  toFun f := f.hom.hom.hom x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem hom_line_eq_zero {χ ψ : Z2 →* ℂ} (h : χ g0 ≠ ψ g0) (f : line χ ⟶ line ψ) : f = 0 := by
  refine hom_ext' fun t => ?_
  have h1 := map_rho_line f t
  rw [line_ρ, ← smul_eq_mul (χ g0), map_smul, smul_eq_mul] at h1
  have : (χ g0 - ψ g0) * f.hom.hom.hom t = 0 := by rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h)

theorem id_line_ne_zero (χ : Z2 →* ℂ) : 𝟙 (line χ) ≠ 0 := fun h =>
  one_ne_zero (congrArg (fun f : line χ ⟶ line χ => f.hom.hom.hom (1 : ℂ)) h)

/-- `triv ≇ sgn`. -/
theorem not_iso_triv_sgn : IsEmpty (triv ≅ sgn) := by
  refine ⟨fun e => id_line_ne_zero 1 ?_⟩
  have h0 : e.hom = 0 := hom_line_eq_zero (by rw [sgnChar_g0]; norm_num) e.hom
  rw [← e.hom_inv_id, h0, Limits.zero_comp]

theorem triv_ne_sgn : triv ≠ sgn := fun h => not_iso_triv_sgn.false (eqToIso h)

/-- BW's set `J = {triv, sgn}`. -/
abbrev J : Set Rep2 := {triv, sgn}

theorem lift_comp_surj {X Y : Rep2} {χ : Z2 →* ℂ} (hχ : χ g0 * χ g0 = 1) (h : X ⟶ Y) :
    ∃ w : (X ⟶ line χ) ⊗[ℂ] (line χ ⟶ Y),
      TensorProduct.lift (Linear.comp X (line χ) Y) w = projHom X (χ g0) ≫ h := by
  let b := Module.Basis.ofVectorSpace ℂ X
  let φ : _ → (X ⟶ line χ) := fun i => mkHom ((b.coord i) ∘ₗ proj X (χ g0)) fun x => by
    simp only [LinearMap.coe_comp, Function.comp_apply, proj_rho hχ, map_smul, smul_eq_mul]
    exact (line_ρ χ g0 _).symm
  let y : _ → (line χ ⟶ Y) := fun i =>
    mkHom (LinearMap.toSpanSingleton ℂ Y (h.hom.hom.hom (proj X (χ g0) (b i)))) fun t => by
      simp only [LinearMap.toSpanSingleton_apply, map_smul, ← comm_apply]
      rw [line_ρ, rho_proj, proj_rho hχ, map_smul, smul_smul, mul_comm]
  refine ⟨∑ i, φ i ⊗ₜ y i, hom_ext' fun x => ?_⟩
  rw [map_sum]
  change evalAt x (∑ i, _) = _
  rw [map_sum]
  simp only [TensorProduct.lift.tmul, Linear.comp_apply]
  change ∑ i, (y i).hom.hom.hom ((φ i).hom.hom.hom x) = h.hom.hom.hom (proj X (χ g0) x)
  change ∑ i, b.coord i (proj X (χ g0) x) • h.hom.hom.hom (proj X (χ g0) (b i)) = _
  conv_rhs => rw [← proj_proj hχ x, ← b.sum_repr (proj X (χ g0) x)]
  simp only [map_sum, map_smul, Module.Basis.coord_apply]

theorem projHom_add (X : Rep2) : projHom X 1 + projHom X (-1) = 𝟙 X :=
  hom_ext' fun x => proj_add_proj X x

theorem compSum_surjective (X Y : Rep2) : Function.Surjective (compSum ℂ J X Y) := by
  classical
  intro h
  obtain ⟨w1, hw1⟩ := lift_comp_surj one_g0 h
  obtain ⟨w2, hw2⟩ := lift_comp_surj sgn_g0 h
  let a1 : J := ⟨triv, Or.inl rfl⟩
  let a2 : J := ⟨sgn, Or.inr rfl⟩
  refine ⟨DirectSum.lof ℂ J (fun a : J => (X ⟶ a.1) ⊗[ℂ] (a.1 ⟶ Y)) a1 w1 +
    DirectSum.lof ℂ J (fun a : J => (X ⟶ a.1) ⊗[ℂ] (a.1 ⟶ Y)) a2 w2, ?_⟩
  rw [map_add]
  simp only [compSum, DirectSum.toModule_lof]
  rw [hw1, hw2, sgnChar_g0, MonoidHom.one_apply, ← Preadditive.add_comp, projHom_add,
    Category.id_comp]

/-- A morphism of `Rep(ℤ/2)` as its underlying linear map. -/
def toLin (X Y : Rep2) : (X ⟶ Y) →ₗ[ℂ] (X →ₗ[ℂ] Y) where
  toFun f := f.hom.hom.hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toLin_injective (X Y : Rep2) : Function.Injective (toLin X Y) :=
  fun _ _ h => hom_ext' fun x => LinearMap.congr_fun h x

/-- A morphism out of a line as its value at `1`. -/
def atOne (χ : Z2 →* ℂ) (Y : Rep2) : (line χ ⟶ Y) →ₗ[ℂ] Y where
  toFun g := g.hom.hom.hom (1 : ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem line_map_apply {χ : Z2 →* ℂ} {Y : Rep2} (g : line χ ⟶ Y) (t : ℂ) :
    g.hom.hom.hom t = t • g.hom.hom.hom (1 : ℂ) := by
  rw [← map_smul, smul_eq_mul, mul_one]

theorem atOne_injective (χ : Z2 →* ℂ) (Y : Rep2) : Function.Injective (atOne χ Y) :=
  fun g g' h => hom_ext' fun t => by
    rw [line_map_apply g, line_map_apply g']
    exact congrArg (t • ·) h

theorem lift_comp_injective (X Y : Rep2) (χ : Z2 →* ℂ) :
    Function.Injective (TensorProduct.lift (Linear.comp (S := ℂ) X (line χ) Y)) := by
  have e : toLin X Y ∘ₗ TensorProduct.lift (Linear.comp (S := ℂ) X (line χ) Y) =
      dualTensorHom ℂ X Y ∘ₗ TensorProduct.map (toLin X (line χ)) (atOne χ Y) := by
    refine TensorProduct.ext' fun f g => LinearMap.ext fun x => ?_
    change g.hom.hom.hom (f.hom.hom.hom x) = f.hom.hom.hom x • g.hom.hom.hom (1 : ℂ)
    exact line_map_apply g _
  intro w1 w2 h
  have h2 := congrArg (toLin X Y) h
  change (toLin X Y ∘ₗ _) w1 = (toLin X Y ∘ₗ _) w2 at h2
  rw [e] at h2
  exact TensorProduct.map_injective_of_flat_flat _ _ (toLin_injective _ _)
    (atOne_injective χ Y) ((dualTensorHom_bijective (R := ℂ)).1 h2)

theorem line_ne_line {χ ψ : Z2 →* ℂ} (h : χ g0 ≠ ψ g0) : line χ ≠ line ψ := fun e =>
  id_line_ne_zero χ (calc 𝟙 (line χ) = eqToHom e ≫ eqToHom e.symm := by simp
    _ = 0 := by rw [hom_line_eq_zero h (eqToHom e), Limits.zero_comp])

theorem projHom_comp_compSum {X Y : Rep2} {χ ψ : Z2 →* ℂ} (hχ : χ g0 * χ g0 = 1)
    (hψ : ψ g0 * ψ g0 = 1) (hψχ : -ψ g0 = χ g0) (ha : line χ ∈ J)
    (hJ : ∀ a ∈ J, a = line χ ∨ a = line ψ) (s) :
    projHom X (χ g0) ≫ compSum ℂ J X Y s = TensorProduct.lift (Linear.comp X (line χ) Y)
      (DirectSum.component ℂ J (fun a : J => (X ⟶ a.1) ⊗[ℂ] (a.1 ⟶ Y)) ⟨line χ, ha⟩ s) := by
  classical
  change (Linear.leftComp ℂ Y (projHom X (χ g0)) ∘ₗ compSum ℂ J X Y) s =
    (TensorProduct.lift (Linear.comp (S := ℂ) X (line χ) Y) ∘ₗ
      DirectSum.component ℂ J (fun a : J => (X ⟶ a.1) ⊗[ℂ] (a.1 ⟶ Y)) ⟨line χ, ha⟩) s
  congr 1
  refine DirectSum.linearMap_ext ℂ fun b => TensorProduct.ext' fun f g => ?_
  rcases b with ⟨b, hb⟩
  simp only [compSum, LinearMap.coe_comp, Function.comp_apply, DirectSum.toModule_lof,
    TensorProduct.lift.tmul, Linear.comp_apply, Linear.leftComp_apply]
  rcases hJ b hb with rfl | rfl
  · rw [DirectSum.component.lof_self, TensorProduct.lift.tmul, Linear.comp_apply,
      ← Category.assoc, projHom_comp_self hχ]
    rfl
  · have hne : (⟨line ψ, hb⟩ : J) ≠ ⟨line χ, ha⟩ := fun h =>
      line_ne_line (χ := ψ) (ψ := χ) (fun e => by
        have h0 : χ g0 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hχ; exact zero_ne_one hχ
        apply h0
        linear_combination (-1 / 2 : ℂ) * (hψχ + e))
        (congrArg Subtype.val h)
    rw [DirectSum.component.of, dif_neg hne, map_zero,
      ← Category.assoc, ← hψχ, projHom_comp_neg hψ, Limits.zero_comp]

theorem mem_J {a : Rep2} (ha : a ∈ J) : a = triv ∨ a = sgn := ha

theorem compSum_injective (X Y : Rep2) : Function.Injective (compSum ℂ J X Y) := by
  classical
  intro s1 s2 h
  have h1 := fun (hχ : (1 : Z2 →* ℂ) g0 * (1 : Z2 →* ℂ) g0 = 1) s =>
    projHom_comp_compSum (X := X) (Y := Y) (ψ := sgnChar) hχ sgn_g0
      (by rw [sgnChar_g0, MonoidHom.one_apply, neg_neg]) (Or.inl rfl)
      (fun a ha => mem_J ha) s
  have h2 := fun s => projHom_comp_compSum (X := X) (Y := Y) (χ := sgnChar) (ψ := 1) sgn_g0
    one_g0 (by rw [sgnChar_g0, MonoidHom.one_apply]) (Or.inr rfl)
    (fun a ha => (mem_J ha).symm) s
  refine DirectSum.ext_component ℂ fun a => ?_
  rcases a with ⟨a, ha⟩
  rcases mem_J ha with rfl | rfl
  · apply lift_comp_injective X Y 1
    rw [← h1 one_g0, ← h1 one_g0, h]
  · apply lift_comp_injective X Y sgnChar
    rw [← h2, ← h2, h]

theorem isSimpleRepresentatives_J : IsSimpleRepresentatives ℂ J := by
  refine ⟨?_, ?_, fun X Y => ⟨compSum_injective X Y, compSum_surjective X Y⟩⟩
  · intro a ha hz
    rcases mem_J ha with rfl | rfl
    · exact id_line_ne_zero _ (hz.eq_of_src _ _)
    · exact id_line_ne_zero _ (hz.eq_of_src _ _)
  · intro a ha b hb hab
    rcases mem_J ha with rfl | rfl <;> rcases mem_J hb with rfl | rfl
    · exact absurd rfl hab
    · exact not_iso_triv_sgn
    · exact ⟨fun e => not_iso_triv_sgn.false e.symm⟩
    · exact absurd rfl hab

theorem id_unit_ne_zero : 𝟙 (𝟙_ Rep2) ≠ 0 := fun h => by
  have := congrArg (fun f : 𝟙_ Rep2 ⟶ 𝟙_ Rep2 => f.hom.hom.hom (1 : ℂ)) h
  exact one_ne_zero (show (1 : ℂ) = 0 from this)

theorem smul_id_unit_eq_zero {c : ℂ} : c • 𝟙 (𝟙_ Rep2) = 0 ↔ c = 0 :=
  smul_eq_zero.trans (or_iff_left id_unit_ne_zero)

theorem bijective_smul_id_unit : Function.Bijective fun c : ℂ => c • 𝟙 (𝟙_ Rep2) := by
  refine ⟨fun a b h => ?_, fun g =>
    ⟨(show ℂ from g.hom.hom.hom (1 : ℂ)), hom_ext' fun (t : ℂ) => ?_⟩⟩
  · have := congrArg (fun g : 𝟙_ Rep2 ⟶ 𝟙_ Rep2 => g.hom.hom.hom (1 : ℂ)) h
    change a • (1 : ℂ) = b • (1 : ℂ) at this
    simpa using this
  · change (show ℂ from g.hom.hom.hom (1 : ℂ)) • t = g.hom.hom.hom t
    rw [show g.hom.hom.hom t = g.hom.hom.hom (t • (1 : ℂ)) by rw [smul_eq_mul, mul_one],
      map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem tracePairing_rep {A B : Rep2} (f : A ⟶ B) (g : B ⟶ A) :
    tracePairing ℂ A B f g = LinearMap.trace ℂ A (g.hom.hom.hom ∘ₗ f.hom.hom.hom) • 𝟙 (𝟙_ Rep2) :=
  leftTrace_rep (f ≫ g)

/-- The average `(h + g h g)/2` of a linear map, an equivariant map. -/
def avg {A B : Rep2} (h : B →ₗ[ℂ] A) : B ⟶ A :=
  mkHom ((1 / 2 : ℂ) • (h + A.ρ g0 ∘ₗ h ∘ₗ B.ρ g0)) fun x => by
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.coe_comp,
      Function.comp_apply, rho_g0_g0, map_smul, map_add]
    rw [add_comm]

theorem trace_avg {A B : Rep2} (f : A ⟶ B) (h : B →ₗ[ℂ] A) :
    LinearMap.trace ℂ A ((avg h).hom.hom.hom ∘ₗ f.hom.hom.hom) =
      LinearMap.trace ℂ A (h ∘ₗ f.hom.hom.hom) := by
  have e : (avg h).hom.hom.hom ∘ₗ f.hom.hom.hom = (1 / 2 : ℂ) • (h ∘ₗ f.hom.hom.hom +
      A.ρ g0 ∘ₗ ((h ∘ₗ f.hom.hom.hom) ∘ₗ A.ρ g0)) := by
    refine LinearMap.ext fun x => ?_
    simp only [avg, mkHom_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.coe_comp,
      Function.comp_apply, comm_apply]
  have : A.ρ g0 ∘ₗ A.ρ g0 = LinearMap.id := LinearMap.ext fun x => rho_g0_g0 A x
  rw [e, map_smul, map_add, LinearMap.trace_comp_comm' ((h ∘ₗ f.hom.hom.hom) ∘ₗ A.ρ g0) (A.ρ g0),
    LinearMap.comp_assoc, this,
    LinearMap.comp_id, ← two_smul ℂ, smul_smul]
  norm_num

theorem exists_trace_ne_zero_rep {A B : Rep2} (f : A ⟶ B) (hf : f ≠ 0) :
    ∃ g : B ⟶ A, LinearMap.trace ℂ A (g.hom.hom.hom ∘ₗ f.hom.hom.hom) ≠ 0 := by
  have hne : f.hom.hom.hom ≠ 0 := fun h => hf (hom_ext' fun x => LinearMap.congr_fun h x)
  obtain ⟨h, hh⟩ := exists_trace_ne_zero (V := A.V) (W := B.V) _ hne
  exact ⟨avg h, by rw [trace_avg]; exact hh⟩

theorem nondegenerate_rep (A B : Rep2) : (tracePairing ℂ A B).Nondegenerate := by
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · by_contra h0
    obtain ⟨g, hg⟩ := exists_trace_ne_zero_rep f h0
    have := hf g
    rw [tracePairing_rep, smul_id_unit_eq_zero] at this
    exact hg this
  · by_contra h0
    obtain ⟨f, hf⟩ := exists_trace_ne_zero_rep g h0
    have := hg f
    rw [tracePairing_rep, smul_id_unit_eq_zero, LinearMap.trace_comp_comm'] at this
    exact hf this

theorem leftDim_line (χ : Z2 →* ℂ) : leftDim (line χ) = 𝟙 (𝟙_ Rep2) := by
  rw [leftDim, leftTrace_rep]
  change LinearMap.trace ℂ ℂ LinearMap.id • _ = _
  rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one, one_smul]

/-- The scalar-simple isomorphism classes of `Rep(ℤ/2)`. -/
abbrev SimpleClasses : Type 1 :=
  {x : _root_.Quotient (isIsomorphicSetoid Rep2) // IsScalarSimple ℂ x.out}

/-- Every scalar-simple object of `Rep(ℤ/2)` is isomorphic to `triv` or `sgn`. -/
theorem exists_iso_J {X : Rep2} (hX : IsScalarSimple ℂ X) : ∃ a ∈ J, Nonempty (X ≅ a) :=
  PivotalCategory.IsPremodular.exists_iso_of_isScalarSimple isSimpleRepresentatives_J hX

theorem isScalarSimple_iff_rep (X : Rep2) :
    IsScalarSimple ℂ X ↔ Nonempty (X ≅ triv) ∨ Nonempty (X ≅ sgn) := by
  refine ⟨fun hX => ?_, fun h => ?_⟩
  · obtain ⟨a, ha, e⟩ := exists_iso_J hX
    rcases mem_J ha with rfl | rfl
    exacts [Or.inl e, Or.inr e]
  · rcases h with h | h
    · obtain ⟨e⟩ := h
      exact PivotalCategory.IsPremodular.isScalarSimple_of_iso e.symm
        (PivotalCategory.IsPremodular.isScalarSimple_of_mem isSimpleRepresentatives_J
          (Or.inl rfl))
    · obtain ⟨e⟩ := h
      exact PivotalCategory.IsPremodular.isScalarSimple_of_iso e.symm
        (PivotalCategory.IsPremodular.isScalarSimple_of_mem isSimpleRepresentatives_J
          (Or.inr rfl))

/-- The class of a member of `J`. -/
def classOf (a : J) : SimpleClasses :=
  ⟨_root_.Quotient.mk _ a.1, PivotalCategory.IsPremodular.isScalarSimple_of_iso
    (_root_.Quotient.mk_out (s := isIsomorphicSetoid Rep2) a.1).some.symm
    (PivotalCategory.IsPremodular.isScalarSimple_of_mem isSimpleRepresentatives_J a.2)⟩

theorem classOf_bijective : Function.Bijective classOf := by
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · obtain ⟨e⟩ := _root_.Quotient.exact (congrArg Subtype.val hab)
    by_contra hne
    exact (isSimpleRepresentatives_J.2.1 a.2 b.2 fun h => hne (Subtype.ext h)).false e
  · obtain ⟨a, ha, ⟨e⟩⟩ := exists_iso_J x.2
    refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
    change _root_.Quotient.mk _ a = x.1
    rw [← _root_.Quotient.out_eq x.1]
    exact _root_.Quotient.sound ⟨e.symm⟩

/-- `Rep(ℤ/2)` has exactly two simple classes. -/
theorem card_simpleClasses : Nat.card SimpleClasses = 2 := by
  rw [← Nat.card_eq_of_bijective _ classOf_bijective, Nat.card_coe_set_eq,
    Set.ncard_pair triv_ne_sgn]

theorem leftDim_out (x : SimpleClasses) : leftDim x.1.out = 𝟙 (𝟙_ Rep2) := by
  obtain ⟨a, ha, ⟨e⟩⟩ := exists_iso_J x.2
  rw [PivotalCategory.IsPremodular.leftDim_eq_of_iso e]
  rcases mem_J ha with rfl | rfl <;> exact leftDim_line _

/-- `∑ d² = 1 + 1 = 2`. -/
theorem globalDim_rep :
    (∑ᶠ x : SimpleClasses, leftDim x.1.out ≫ leftDim x.1.out) = (2 : ℂ) • 𝟙 (𝟙_ Rep2) := by
  have : Finite SimpleClasses :=
    Nat.finite_of_card_ne_zero (by rw [card_simpleClasses]; norm_num)
  have := Fintype.ofFinite SimpleClasses
  simp only [leftDim_out, Category.comp_id]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, card_simpleClasses, ← Nat.cast_smul_eq_nsmul ℂ]
  norm_num

end CenterUnitarySanity.RepZ2

section CentralizerOfSubcategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The centralizer with the double braiding written on `X ⊗ Y`, the order used by
Drinfeld–Gelaki–Nikshych–Ostrik and by Etingof–Gelaki–Nikshych–Ostrik: `X` lies in `D′`
exactly when `c_{Y,X} ∘ c_{X,Y}` is the identity of `X ⊗ Y` for every `Y` of `D`. -/
theorem BraidedCategory.centralizer_iff_monodromy (P : ObjectProperty C) (X : C) :
    centralizer P X ↔ ∀ Y : C, P Y → (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  ⟨fun h _ hY => (Iso.hom_comp_eq_id _).2 ((Iso.comp_hom_eq_id _).1 (h hY)),
    fun h _ hY => (Iso.hom_comp_eq_id _).2 ((Iso.comp_hom_eq_id _).1 (h _ hY))⟩

/-- The centralizer of this file is the centralizer `TensorCat.centralizer` of the library of
tensor categories. -/
theorem BraidedCategory.centralizer_eq_tensorCat_centralizer (P : ObjectProperty C) :
    centralizer P = TensorCat.centralizer P := by
  funext X
  exact propext (centralizer_iff_monodromy P X)

/-- Taking centralizers reverses inclusions: `D ⊂ E` gives `E′ ⊂ D′`. -/
theorem BraidedCategory.centralizer_antitone {P Q : ObjectProperty C} (h : P ≤ Q) :
    centralizer Q ≤ centralizer P := by
  rw [centralizer_eq_tensorCat_centralizer, centralizer_eq_tensorCat_centralizer]
  exact TensorCat.centralizer_anti h

/-- `D ⊂ D″`. -/
theorem BraidedCategory.le_centralizer_centralizer (P : ObjectProperty C) :
    P ≤ centralizer (centralizer P) := by
  rw [centralizer_eq_tensorCat_centralizer, centralizer_eq_tensorCat_centralizer]
  exact TensorCat.le_centralizer_centralizer P

/-- `D‴ = D′`. -/
theorem BraidedCategory.centralizer_centralizer_centralizer (P : ObjectProperty C) :
    centralizer (centralizer (centralizer P)) = centralizer P := by
  simp only [centralizer_eq_tensorCat_centralizer]
  exact TensorCat.centralizer_centralizer_centralizer P

/-- The objects centralizing two classes are those centralizing their union. -/
theorem BraidedCategory.centralizer_sup (P Q : ObjectProperty C) :
    centralizer (P ⊔ Q) = centralizer P ⊓ centralizer Q := by
  simp only [centralizer_eq_tensorCat_centralizer]
  exact TensorCat.centralizer_sup P Q

/-- Every object centralizes the empty class. -/
theorem BraidedCategory.centralizer_bot : centralizer (⊥ : ObjectProperty C) = ⊤ := by
  rw [centralizer_eq_tensorCat_centralizer]
  exact TensorCat.centralizer_bot

/-- A centralizer is closed under tensor products. -/
theorem BraidedCategory.centralizer_tensor (P : ObjectProperty C) {X₁ X₂ : C}
    (h₁ : centralizer P X₁) (h₂ : centralizer P X₂) : centralizer P (X₁ ⊗ X₂) := by
  rw [centralizer_eq_tensorCat_centralizer] at h₁ h₂ ⊢
  exact TensorCat.centralizer_tensor h₁ h₂

/-- A centralizer contains every retract (direct summand) of its objects; in particular it is
closed under isomorphisms. -/
theorem BraidedCategory.centralizer_of_retract (P : ObjectProperty C) {X X' : C}
    (r : Retract X' X) (h : centralizer P X) : centralizer P X' := by
  rw [centralizer_eq_tensorCat_centralizer] at h ⊢
  exact TensorCat.centralizer_of_retract r h

/-- A centralizer contains an object exactly when it contains a dual of it. -/
theorem BraidedCategory.centralizer_dual_iff (P : ObjectProperty C) (X X' : C)
    [ExactPairing X X'] : centralizer P X ↔ centralizer P X' := by
  rw [centralizer_eq_tensorCat_centralizer]
  exact ⟨TensorCat.centralizer_of_exactPairing, TensorCat.centralizer_of_exactPairing_left⟩

/-- A finite direct sum lies in a centralizer exactly when every summand does. -/
theorem BraidedCategory.centralizer_biproduct_iff [Preadditive C] [MonoidalPreadditive C]
    {J : Type} [Fintype J] (P : ObjectProperty C) {f : J → C} (b : Bicone f)
    (hb : b.IsBilimit) : centralizer P b.pt ↔ ∀ j, centralizer P (f j) := by
  rw [centralizer_eq_tensorCat_centralizer]
  exact ⟨fun h j Y hY => (h Y hY).of_bicone_pt j, TensorCat.centralizer_of_isBilimit hb⟩

/-- The centralizer of any class of objects is a fusion subcategory in the sense of
Drinfeld–Gelaki–Nikshych–Ostrik: in a braided category whose tensor product is additive, it
contains the unit object and is closed under tensor products, binary direct sums and direct
summands. -/
theorem BraidedCategory.centralizer_isMonoidal_isClosedUnderBinaryProducts [Preadditive C]
    [MonoidalPreadditive C] (P : ObjectProperty C) :
    (centralizer P).IsMonoidal ∧ (centralizer P).IsClosedUnderBinaryProducts ∧
      (centralizer P).IsStableUnderRetracts := by
  refine ⟨{ prop_unit := centralizer_tensorUnit P
            prop_tensor := fun _ _ h₁ h₂ => centralizer_tensor P h₁ h₂ },
    ⟨fun X => ?_⟩, ⟨fun r h => centralizer_of_retract P r h⟩⟩
  rintro ⟨L⟩
  rw [centralizer_eq_tensorCat_centralizer]
  have ht : IsLimit ((Cone.postcompose (Discrete.natIsoFunctor (F := L.diag)).hom).obj
      (Cone.mk X L.π)) :=
    (IsLimit.postcomposeHomEquiv Discrete.natIsoFunctor _).symm L.isLimit
  exact TensorCat.centralizer_of_isBilimit (biconeIsBilimitOfLimitConeOfIsLimit ht) fun j =>
    (centralizer_eq_tensorCat_centralizer P) ▸ L.prop_diag_obj ⟨j⟩

/-- The symmetric subcategories are those contained in their centralizers: a class of objects
closed under tensor products lies in its own centralizer exactly when its full subcategory,
with the braiding of `C`, is symmetric. -/
theorem BraidedCategory.le_centralizer_self_iff_symmetric (P : ObjectProperty C) [P.IsMonoidal] :
    P ≤ centralizer P ↔
      ∀ X Y : P.FullSubcategory, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  constructor
  · intro h X Y
    apply ObjectProperty.hom_ext
    exact (centralizer_iff_monodromy P X.obj).1 (h X.obj X.property) Y.obj Y.property
  · intro h X hX
    refine (centralizer_iff_monodromy P X).2 fun Y hY => ?_
    exact congrArg (fun f => f.hom) (h ⟨X, hX⟩ ⟨Y, hY⟩)

/-- In a symmetric monoidal category every object centralizes every class of objects. -/
theorem BraidedCategory.centralizer_eq_top_of_symmetric {D : Type u} [Category.{v} D]
    [MonoidalCategory D] [SymmetricCategory D] (P : ObjectProperty D) : centralizer P = ⊤ := by
  funext X
  exact propext ⟨fun _ => trivial, fun _ Y _ => SymmetricCategory.symmetry Y X⟩

/-- A braided monoidal functor `F` carries the centralizer of a class `D` into the centralizer
of the image of `D`. -/
theorem BraidedCategory.centralizer_map {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    [BraidedCategory D] (F : C ⥤ D) [F.Braided] (P : ObjectProperty C) {X : C}
    (h : centralizer P X) : centralizer (fun Z : D => ∃ Y : C, P Y ∧ Z = F.obj Y) (F.obj X) := by
  rw [centralizer_iff_monodromy] at h ⊢
  rintro _ ⟨Y, hY, rfl⟩
  exact TensorCat.Centralize.map F (h Y hY)

/-- Exercise 8.20.2 of Etingof–Gelaki–Nikshych–Ostrik: if the commutative algebra `A` lies in
the centralizer of the commutative algebra `B`, then `A ⊗ B`, with the multiplication
`(μ_A ⊗ μ_B) ∘ (A ⊗ c_{B,A} ⊗ B)`, is a commutative algebra. -/
theorem BraidedCategory.isCommMonObj_tensor_of_centralizer {A B : C} [MonObj A] [MonObj B]
    [IsCommMonObj A] [IsCommMonObj B] (h : centralizer (fun Y : C => Y = B) A) :
    IsCommMonObj (A ⊗ B) where
  mul_comm := by
    have h' : (β_ B A).hom = (β_ A B).inv :=
      (Iso.comp_hom_eq_id _).1 (h rfl)
    simp [← IsIso.inv_comp_eq, tensorμ, ← associator_inv_naturality_left_assoc,
      ← associator_naturality_right_assoc, h', ← tensorHom_def_assoc, -whiskerRight_tensor,
      -tensor_whiskerLeft, MonObj.tensorObj.mul_def, ← MonoidalCategory.whiskerLeft_comp_assoc,
      -MonoidalCategory.whiskerLeft_comp]

end CentralizerOfSubcategory

section ReverseEmbedding

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The values of `Ĩ`: the object `Ĩ(X)` is `X` with the half-braiding `ẽ_X(Y) = c̃(X, Y) =
c(Y, X)⁻¹`, and `Ĩ(f) = f`. -/
theorem Center.ofReverseBraided_obj_map {X X' : C} (Y : C) (f : X ⟶ X') :
    ((Center.ofReverseBraided C).obj X).1 = X ∧
      (((Center.ofReverseBraided C).obj X).2.β Y).hom = (β_ Y X).inv ∧
      ((Center.ofReverseBraided C).map f).f = f :=
  ⟨rfl, rfl, rfl⟩

/-- The functor `Ĩ` of this file is the functor `TensorCat.DrinfeldCenter.ofReverseBraided` of
the library of tensor categories. -/
theorem Center.ofReverseBraided_eq_tensorCat_ofReverseBraided :
    Center.ofReverseBraided C = TensorCat.DrinfeldCenter.ofReverseBraided C :=
  rfl

/-- `Ĩ` is faithful. -/
theorem Center.ofReverseBraided_faithful : (Center.ofReverseBraided C).Faithful where
  map_injective h := congrArg (fun g => g.f) h

/-- `Ĩ` is full: every morphism of `C` commutes with the braidings. -/
theorem Center.ofReverseBraided_full : (Center.ofReverseBraided C).Full where
  map_surjective g := ⟨g.f, Center.Hom.ext rfl⟩

/-- `Ĩ` is injective on objects. -/
theorem Center.ofReverseBraided_obj_injective :
    Function.Injective (Center.ofReverseBraided C).obj := fun _ _ h =>
  congrArg (fun Z : Center C => Z.1) h

omit [BraidedCategory C] in
/-- Two objects of the centre with the same underlying object and the same half-braidings are
equal. -/
theorem Center.ext_of_β_eq {X : C} (b b' : HalfBraiding X) (h : ∀ U : C, b.β U = b'.β U) :
    (⟨X, b⟩ : Center C) = ⟨X, b'⟩ := by
  obtain ⟨β, h1, h2⟩ := b
  obtain ⟨β', h1', h2'⟩ := b'
  obtain rfl : β = β' := funext h
  rfl

/-- `Ĩ` preserves tensor products on the nose: by the hexagon identity the half-braiding of
`Ĩ(X) ⊗ Ĩ(Y)` in the centre is the reversed braiding of `X ⊗ Y`. -/
theorem Center.ofReverseBraided_obj_tensor (X Y : C) :
    (Center.ofReverseBraided C).obj X ⊗ (Center.ofReverseBraided C).obj Y =
      (Center.ofReverseBraided C).obj (X ⊗ Y) := by
  refine Center.ext_of_β_eq C _ _ fun U => Iso.ext ?_
  change (α_ X Y U).hom ≫ X ◁ (β_ U Y).inv ≫ (α_ X U Y).inv ≫ (β_ U X).inv ▷ Y ≫
    (α_ U X Y).hom = (β_ U (X ⊗ Y)).inv
  simp

/-- `Ĩ` preserves the unit object on the nose. -/
theorem Center.ofReverseBraided_obj_unit :
    (Center.ofReverseBraided C).obj (𝟙_ C) = 𝟙_ (Center C) := by
  refine Center.ext_of_β_eq C _ _ fun U => Iso.ext ?_
  change (β_ U (𝟙_ C)).inv = (λ_ U).hom ≫ (ρ_ U).inv
  simp

/-- `Ĩ` is strict monoidal: the structure morphisms of its monoidal structure are identities. -/
theorem Center.ofReverseBraided_μ_ε (X Y : C) :
    (Functor.LaxMonoidal.μ (Center.ofReverseBraided C) X Y).f = 𝟙 (X ⊗ Y) ∧
      (Functor.LaxMonoidal.ε (Center.ofReverseBraided C)).f = 𝟙 (𝟙_ C) :=
  ⟨rfl, rfl⟩

/-- The braiding of the centre between `Ĩ(X)` and `Ĩ(Y)` is the reversed braiding
`c̃(X, Y) = c(Y, X)⁻¹` of `C`. -/
theorem Center.braiding_ofReverseBraided (X Y : C) :
    (β_ ((Center.ofReverseBraided C).obj X) ((Center.ofReverseBraided C).obj Y)).hom.f =
      (β_ Y X).inv :=
  rfl

/-- `Ĩ` is a braided functor on `C̃`: it carries the reversed braiding `c̃(X, Y) = c(Y, X)⁻¹`
to the braiding of the centre, through its monoidal structure. -/
theorem Center.ofReverseBraided_map_reverseBraiding (X Y : C) :
    Functor.LaxMonoidal.μ (Center.ofReverseBraided C) X Y ≫
        (Center.ofReverseBraided C).map (β_ Y X).inv =
      (β_ ((Center.ofReverseBraided C).obj X) ((Center.ofReverseBraided C).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (Center.ofReverseBraided C) Y X := by
  apply Center.Hom.ext
  change 𝟙 _ ≫ (β_ Y X).inv = (β_ Y X).inv ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- `Ĩ` carries a structure of braided functor on `C̃`, the category `C` with the reversed
braiding, whose monoidal structure is the one declared with `Ĩ`. -/
theorem Center.ofReverseBraided_braided :
    ∃ h : @Functor.Braided C _ _ (reverseBraiding C) (Center C) _ _ _
        (Center.ofReverseBraided C),
      h.toMonoidal = (inferInstance : (Center.ofReverseBraided C).Monoidal) :=
  ⟨@Functor.Braided.mk C _ _ (reverseBraiding C) (Center C) _ _ _ _ inferInstance
    (fun X Y => Center.ofReverseBraided_map_reverseBraiding C X Y), rfl⟩

/-- The images of `I` and of `Ĩ` centralize each other in the centre: the double braiding of
`I(X)` and `Ĩ(Y)` is `c(X, Y) ∘ c(X, Y)⁻¹`, the identity. -/
theorem Center.braiding_ofBraided_ofReverseBraided (X Y : C) :
    (β_ ((Center.ofBraided C).obj X) ((Center.ofReverseBraided C).obj Y)).hom ≫
      (β_ ((Center.ofReverseBraided C).obj Y) ((Center.ofBraided C).obj X)).hom = 𝟙 _ :=
  Center.Hom.ext (β_ X Y).hom_inv_id

/-- The objects of the centre that centralize the image of `I` are exactly the objects `Ĩ(Y)`:
the image of `Ĩ` is the centralizer of the image of `I`. -/
theorem Center.centralizer_range_ofBraided (Z : Center C) :
    centralizer (fun W : Center C => W ∈ Set.range (Center.ofBraided C).obj) Z ↔
      Z ∈ Set.range (Center.ofReverseBraided C).obj := by
  constructor
  · intro h
    obtain ⟨X, b⟩ := Z
    refine ⟨X, (Center.ext_of_β_eq C _ _ fun U => Iso.ext ?_).symm⟩
    have h1 : (β_ U X).hom ≫ (b.β U).hom = 𝟙 (U ⊗ X) :=
      congrArg (fun g => g.f) (h ⟨U, rfl⟩)
    change (b.β U).hom = (β_ U X).inv
    rw [← Category.comp_id (β_ U X).inv, ← h1, Iso.inv_hom_id_assoc]
  · rintro ⟨Y, rfl⟩ _ ⟨X, rfl⟩
    exact Center.braiding_ofBraided_ofReverseBraided C X Y

/-- The objects of the centre that centralize the image of `Ĩ` are exactly the objects `I(X)`. -/
theorem Center.centralizer_range_ofReverseBraided (Z : Center C) :
    centralizer (fun W : Center C => W ∈ Set.range (Center.ofReverseBraided C).obj) Z ↔
      Z ∈ Set.range (Center.ofBraided C).obj := by
  constructor
  · intro h
    obtain ⟨X, b⟩ := Z
    refine ⟨X, (Center.ext_of_β_eq C _ _ fun U => Iso.ext ?_).symm⟩
    have h1 : (β_ X U).inv ≫ (b.β U).hom = 𝟙 (U ⊗ X) :=
      congrArg (fun g => g.f) (h ⟨U, rfl⟩)
    change (b.β U).hom = (β_ X U).hom
    rw [← Category.comp_id (β_ X U).hom, ← h1, Iso.hom_inv_id_assoc]
  · rintro ⟨X, rfl⟩ _ ⟨Y, rfl⟩
    exact Center.Hom.ext (β_ X Y).inv_hom_id

/-- `Ĩ(X) = I(X)` exactly when `X` centralizes every object of `C`. -/
theorem Center.ofReverseBraided_obj_eq_ofBraided_obj_iff (X : C) :
    (Center.ofReverseBraided C).obj X = (Center.ofBraided C).obj X ↔
      centralizer (⊤ : ObjectProperty C) X := by
  constructor
  · intro h Y _
    have h1 : (β_ Y X).inv = (β_ X Y).hom :=
      congrArg (fun b : HalfBraiding X => (b.β Y).hom) (sigma_mk_injective h)
    rw [← h1, Iso.hom_inv_id]
  · intro h
    refine Center.ext_of_β_eq C _ _ fun Y => Iso.ext ?_
    change (β_ Y X).inv = (β_ X Y).hom
    rw [← Category.comp_id (β_ Y X).inv, ← h (show (⊤ : ObjectProperty C) Y from trivial),
      Iso.inv_hom_id_assoc]

end ReverseEmbedding

namespace CenterUnitarySanity.PointedToric

open TensorCat (Bicharacter Pointed)

/-- In the pointed braided category of a bicharacter `b` on an abelian group, an object `X`
centralizes a class `D` exactly when `b(X, Y) b(Y, X) = 1` for every `Y` of `D`. -/
theorem pointed_centralizer_iff {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R]
    (b : Bicharacter G R) (P : ObjectProperty (Pointed b)) (X : Pointed b) :
    centralizer P X ↔
      ∀ Y : Pointed b, P Y → b.toFun X.deg Y.deg * b.toFun Y.deg X.deg = 1 := by
  rw [centralizer_iff_monodromy]
  exact forall₂_congr fun Y _ => Pointed.doubleBraiding_eq_id_iff X Y

/-- The bicharacter `((a, a'), (c, c')) ↦ (-1)^(a c')` on `ℤ/2 × ℤ/2`, with values `±1`. -/
def toricBicharacter : Bicharacter (ZMod 2 × ZMod 2) ℤ where
  toFun x y := (-1) ^ (x.1.val * y.2.val)
  map_add_left := by decide
  map_add_right := by decide

/-- The simple objects of the toric code: the pointed braided category of `toricBicharacter`,
with objects `1 = (0, 0)`, `e = (1, 0)`, `m = (0, 1)`, `ψ = (1, 1)` and braiding
`c_{x,y} = (-1)^(x₁ y₂)`. -/
abbrev Toric : Type :=
  Pointed toricBicharacter

/-- The electric charge `e`. -/
def e : Toric :=
  ⟨(1, 0)⟩

/-- The magnetic charge `m`. -/
def m : Toric :=
  ⟨(0, 1)⟩

/-- The fermion `ψ = e ⊗ m`. -/
def ψ : Toric :=
  ⟨(1, 1)⟩

/-- The centralizer of `⟨e⟩ = {1, e}` in the toric code is `{1, e}` again: `e` is a boson and
braids with `m` and `ψ` by `-1`. -/
theorem toric_centralizer_e (X : Toric) :
    centralizer (fun Y : Toric => Y = 𝟙_ Toric ∨ Y = e) X ↔ X = 𝟙_ Toric ∨ X = e := by
  rw [pointed_centralizer_iff]
  obtain ⟨g⟩ := X
  change (∀ Y : Toric, Y = ⟨0⟩ ∨ Y = ⟨(1, 0)⟩ →
    toricBicharacter.toFun g Y.deg * toricBicharacter.toFun Y.deg g = 1) ↔
    (⟨g⟩ : Toric) = ⟨0⟩ ∨ (⟨g⟩ : Toric) = ⟨(1, 0)⟩
  simp only [forall_eq_or_imp, forall_eq, Pointed.mk.injEq]
  revert g
  decide

/-- The magnetic charge does not centralize the electric charge: `c_{e,m} ∘ c_{m,e} = -1`. -/
theorem toric_m_not_mem_centralizer_e : ¬ centralizer (fun Y : Toric => Y = e) m := by
  rw [pointed_centralizer_iff]
  simp only [forall_eq]
  decide

/-- The fermion `ψ` centralizes itself and the unit but neither `e` nor `m`: the centralizer of
`{1, ψ}` is `{1, ψ}`, although `ψ` braids with itself by `-1`. -/
theorem toric_centralizer_ψ (X : Toric) :
    centralizer (fun Y : Toric => Y = 𝟙_ Toric ∨ Y = ψ) X ↔ X = 𝟙_ Toric ∨ X = ψ := by
  rw [pointed_centralizer_iff]
  obtain ⟨g⟩ := X
  change (∀ Y : Toric, Y = ⟨0⟩ ∨ Y = ⟨(1, 1)⟩ →
    toricBicharacter.toFun g Y.deg * toricBicharacter.toFun Y.deg g = 1) ↔
    (⟨g⟩ : Toric) = ⟨0⟩ ∨ (⟨g⟩ : Toric) = ⟨(1, 1)⟩
  simp only [forall_eq_or_imp, forall_eq, Pointed.mk.injEq]
  revert g
  decide

/-- Only the unit object centralizes every object of the toric code. -/
theorem toric_centralizer_top (X : Toric) :
    centralizer (⊤ : ObjectProperty Toric) X ↔ X = 𝟙_ Toric := by
  rw [pointed_centralizer_iff]
  obtain ⟨g⟩ := X
  change (∀ Y : Toric, True → toricBicharacter.toFun g Y.deg * toricBicharacter.toFun Y.deg g = 1) ↔
    (⟨g⟩ : Toric) = ⟨0⟩
  simp only [forall_true_left, Pointed.mk.injEq]
  constructor
  · intro h
    have h1 := h ⟨(1, 0)⟩
    have h2 := h ⟨(0, 1)⟩
    clear h
    revert h1 h2 g
    decide
  · rintro rfl Y
    obtain ⟨y⟩ := Y
    revert y
    decide

/-- Every object of the toric code centralizes the unit object. -/
theorem toric_centralizer_unit :
    centralizer (fun Y : Toric => Y = 𝟙_ Toric) = ⊤ := by
  funext X
  refine propext ⟨fun _ => trivial, fun _ => ?_⟩
  rw [pointed_centralizer_iff]
  simp only [forall_eq]
  obtain ⟨g⟩ := X
  revert g
  decide

/-- In the toric code `Ĩ(e)` and `I(e)` are different objects of the centre: their
half-braidings at `m` are `c(m, e)⁻¹ = 1` and `c(e, m) = -1`. -/
theorem toric_ofReverseBraided_ne_ofBraided :
    (Center.ofReverseBraided Toric).obj e ≠ (Center.ofBraided Toric).obj e ∧
      Pointed.scalar (((Center.ofReverseBraided Toric).obj e).2.β m).hom = 1 ∧
      Pointed.scalar (((Center.ofBraided Toric).obj e).2.β m).hom = -1 := by
  refine ⟨fun h => ?_, by decide, by decide⟩
  have h1 : Pointed.scalar (β_ m e).inv = Pointed.scalar (β_ e m).hom :=
    congrArg (fun b : HalfBraiding e => Pointed.scalar (b.β m).hom) (sigma_mk_injective h)
  revert h1
  decide

/-- The bicharacter `((a, a'), (c, c')) ↦ 2^(a c')` on `ℤ/3 × ℤ/3` with values in the units of
`ℤ/7`, where `2` has order three: it is neither symmetric nor of order two. -/
def ternaryBicharacter : Bicharacter (ZMod 3 × ZMod 3) (ZMod 7) where
  toFun x y := (⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ) ^ (x.1.val * y.2.val)
  map_add_left := by decide
  map_add_right := by decide

/-- The pointed braided category of `ternaryBicharacter`, with braiding
`c_{x,y} = 2^(x₁ y₂)`. -/
abbrev Ternary : Type :=
  Pointed ternaryBicharacter

/-- The object `x = (1, 0)`. -/
def x : Ternary :=
  ⟨(1, 0)⟩

/-- The object `y = (0, 1)`. -/
def y : Ternary :=
  ⟨(0, 1)⟩

/-- In the pointed braided category of `ternaryBicharacter`, where `c(x, y) = 2` and
`c(y, x) = 1`: the half-braiding of `Ĩ(y)` at `x` is `c̃(y, x) = c(x, y)⁻¹ = 4`, that of `Ĩ(x)`
at `y` is `c(y, x)⁻¹ = 1`, while those of `I(y)` at `x` and of `I(x)` at `y` are `1` and `2`. -/
theorem ternary_ofReverseBraided_halfBraiding :
    Pointed.scalar (((Center.ofReverseBraided Ternary).obj y).2.β x).hom = 4 ∧
      Pointed.scalar (((Center.ofReverseBraided Ternary).obj x).2.β y).hom = 1 ∧
      Pointed.scalar (((Center.ofBraided Ternary).obj y).2.β x).hom = 1 ∧
      Pointed.scalar (((Center.ofBraided Ternary).obj x).2.β y).hom = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The tensor product of the pointed category of a bicharacter is additive in each variable. -/
instance pointed_monoidalPreadditive {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} : MonoidalPreadditive (Pointed b) where
  whiskerLeft_zero := Pointed.hom_ext (by simp)
  zero_whiskerRight := Pointed.hom_ext (by simp)
  whiskerLeft_add _ _ := Pointed.hom_ext (by simp)
  add_whiskerRight _ _ := Pointed.hom_ext (by simp)

/-- The tensor product of the pointed category of a bicharacter is linear in each variable. -/
instance pointed_monoidalLinear {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R]
    {b : Bicharacter G R} : MonoidalLinear R (Pointed b) where
  whiskerLeft_smul _ _ _ _ _ := Pointed.hom_ext (by simp)
  smul_whiskerRight _ _ _ _ _ := Pointed.hom_ext (by simp)

/-- The toric code bicharacter with values in the units of `ℚ`. -/
def ratToric : Bicharacter (ZMod 2 × ZMod 2) ℚ where
  toFun x y := (-1) ^ (x.1.val * y.2.val)
  map_add_left := by decide +kernel
  map_add_right := by decide +kernel

/-- In the product of two copies of the toric code over `ℚ` the braiding of `1 ⊠ e` past `1 ⊠ m`
is `-1` and that of `1 ⊠ m` past `1 ⊠ e` is `1`, read off by the linear forms that multiply the
scalars of the two factors. -/
theorem ratToricBox_braiding_value :
    ∀ X Y : LinearTensor ℚ (Pointed ratToric) (Pointed ratToric),
      X = ⟨⟨0⟩, ⟨(1, 0)⟩⟩ → Y = ⟨⟨0⟩, ⟨(0, 1)⟩⟩ →
      ∀ (Ψ : (X ⊗ Y ⟶ Y ⊗ X) →ₗ[ℚ] ℚ) (Ψ' : (Y ⊗ X ⟶ X ⊗ Y) →ₗ[ℚ] ℚ),
        (∀ f g, Ψ (f ⊗ₜ[ℚ] g) = Pointed.scalar f * Pointed.scalar g) →
        (∀ f g, Ψ' (f ⊗ₜ[ℚ] g) = Pointed.scalar f * Pointed.scalar g) →
        Ψ (β_ X Y).hom = -1 ∧ Ψ' (β_ Y X).hom = 1 := by
  rintro X Y rfl rfl Ψ Ψ' hΨ hΨ'
  refine ⟨(hΨ _ _).trans ?_, (hΨ' _ _).trans ?_⟩
  · norm_num [ratToric, ZMod.val_one]
  · norm_num [ratToric, ZMod.val_one]

end CenterUnitarySanity.PointedToric

namespace CenterUnitarySanity.ToricCodeFusion

open PointedFusion ToricCodePointed
open scoped PointedFusion.HMat PointedFusion.GMat

/-- The double braiding sign `b(y, x) b(x, y) = (-1)^(x₁ y₂ + x₂ y₁)` of the toric code. -/
def dbl (y x : ZMod 2 × ZMod 2) : ℤ := toricSign.b y x * toricSign.b x y

/-- The fusion subcategory `⟨e⟩` of the toric code generated by the boson `e = (1, 0)`: the
objects all of whose basis vectors have degree `0` or `e`, that is, second coordinate `0`. -/
def eLine : ObjectProperty ToricCode := fun X => ∀ a, (X.deg a).2 = 0

/-- The objects all of whose basis vectors have degree `0` or `m = (0, 1)`. -/
def mLine : ObjectProperty ToricCode := fun X => ∀ a, (X.deg a).1 = 0

/-- The copy of the vector spaces in the toric code: the objects graded in degree `0` alone. -/
def vecPart : ObjectProperty ToricCode := fun X => ∀ a, X.deg a = 0

/-- The simple object `e`, a line in degree `(1, 0)`. -/
abbrev e : ToricCode := GMat.simpleObj toricSign (1, 0)

/-- The simple object `m`, a line in degree `(0, 1)`. -/
abbrev m : ToricCode := GMat.simpleObj toricSign (0, 1)

/-- In the toric code the double braiding of `X` and `Y` is the identity exactly when the
double braiding sign is `1` on every pair of basis vectors. -/
theorem monodromy_eq_id_iff (X Y : ToricCode) :
    (β_ Y X).hom ≫ (β_ X Y).hom = 𝟙 (Y ⊗ X) ↔ ∀ a b, dbl (Y.deg a) (X.deg b) = 1 := by
  have key : ∀ a b, GMat.bc toricSign (Y.deg a) (X.deg b) *
      GMat.bc toricSign (X.deg b) (Y.deg a) = ((dbl (Y.deg a) (X.deg b) : ℤ) : ℂ) := by
    intro a b
    simp only [GMat.bc, dbl, Int.cast_mul]
  constructor
  · intro h a b
    have h' := congrArg (fun f : Y ⊗ X ⟶ Y ⊗ X => f.1 (a, b) (a, b)) h
    simp only [GMat.monodromy_val, GMat.id_val, HMat.wperm, HMat.id_apply, id, if_true,
      key] at h'
    exact_mod_cast h'
  · intro h
    apply Subtype.ext
    rw [GMat.monodromy_val, GMat.id_val, HMat.id_eq_wperm]
    exact HMat.wperm_congr (fun _ => rfl) (fun p => by rw [key, h p.1 p.2]; simp)

theorem dbl_e_iff : ∀ x : ZMod 2 × ZMod 2, dbl (1, 0) x = 1 ↔ x.2 = 0 := by decide

theorem dbl_of_snd : ∀ y x : ZMod 2 × ZMod 2, y.2 = 0 → x.2 = 0 → dbl y x = 1 := by decide

theorem dbl_m_iff : ∀ x : ZMod 2 × ZMod 2, dbl (0, 1) x = 1 ↔ x.1 = 0 := by decide

theorem dbl_of_fst : ∀ y x : ZMod 2 × ZMod 2, y.1 = 0 → x.1 = 0 → dbl y x = 1 := by decide

theorem dbl_all_iff : ∀ x : ZMod 2 × ZMod 2, (∀ y, dbl y x = 1) ↔ x = 0 := by decide

theorem dbl_zero : ∀ y : ZMod 2 × ZMod 2, dbl y 0 = 1 ∧ dbl 0 y = 1 := by decide

/-- The toric code with its direct sums, a braided fusion category: finite matrices graded by
`ℤ/2 × ℤ/2`, braided by `(-1)^(x₁ y₂)`. The centralizer of the fusion subcategory `⟨e⟩` is
`⟨e⟩` itself: the objects centralizing the boson `e` are those graded in `{1, e}`. -/
theorem toricCode_centralizer_eLine : centralizer eLine = eLine := by
  funext X
  apply propext
  constructor
  · intro h a
    exact (dbl_e_iff (X.deg a)).1 ((monodromy_eq_id_iff X e).1 (h fun _ => rfl) PUnit.unit a)
  · intro hX Y hY
    exact (monodromy_eq_id_iff X Y).2 fun a b => dbl_of_snd _ _ (hY a) (hX b)

/-- The centralizer of the objects graded in `{1, m}` is this class itself. -/
theorem toricCode_centralizer_mLine : centralizer mLine = mLine := by
  funext X
  apply propext
  constructor
  · intro h a
    exact (dbl_m_iff (X.deg a)).1 ((monodromy_eq_id_iff X m).1 (h fun _ => rfl) PUnit.unit a)
  · intro hX Y hY
    exact (monodromy_eq_id_iff X Y).2 fun a b => dbl_of_fst _ _ (hY a) (hX b)

/-- `C′` is the copy of the vector spaces, the objects graded in degree `0` alone: the toric
code is non-degenerate. -/
theorem toricCode_centralizer_top : centralizer (⊤ : ObjectProperty ToricCode) = vecPart := by
  funext X
  apply propext
  constructor
  · intro h a
    refine (dbl_all_iff (X.deg a)).1 fun y => ?_
    exact (monodromy_eq_id_iff X (GMat.simpleObj toricSign y)).1 (h trivial) PUnit.unit a
  · intro hX Y _
    exact (monodromy_eq_id_iff X Y).2 fun a b => by rw [hX b]; exact (dbl_zero _).1

/-- The centralizer of the copy of the vector spaces is the whole toric code. -/
theorem toricCode_centralizer_vecPart : centralizer vecPart = ⊤ := by
  funext X
  apply propext
  refine ⟨fun _ => trivial, fun _ Y hY => ?_⟩
  exact (monodromy_eq_id_iff X Y).2 fun a b => by rw [hY a]; exact (dbl_zero _).2

/-- The simple object `e` lies in `⟨e⟩′`, and the simple object `m` does not: the double
braiding of `e` and `m` is `-1`. -/
theorem toricCode_e_mem_m_not_mem_centralizer_eLine :
    centralizer eLine e ∧ ¬ centralizer eLine m := by
  rw [toricCode_centralizer_eLine]
  exact ⟨fun _ => rfl, fun h => absurd (h PUnit.unit) (by decide)⟩

/-- `⟨e⟩ ⊂ ⟨e⟩′`, so that `⟨e⟩` is symmetric, while the toric code is not contained in its own
centralizer: it is not symmetric. -/
theorem toricCode_eLine_le_centralizer_not_top_le :
    eLine ≤ centralizer eLine ∧ ¬ (⊤ : ObjectProperty ToricCode) ≤ centralizer ⊤ := by
  refine ⟨fun X hX => by rw [toricCode_centralizer_eLine]; exact hX, fun h => ?_⟩
  have he := h e trivial
  rw [toricCode_centralizer_top] at he
  exact absurd (he PUnit.unit) (by decide)

/-- The diagonal idempotent of `X` picking out the basis vector `a`. -/
def proj (X : ToricCode) (a : X.X.ι) : X ⟶ X :=
  GMat.wp id (fun _ => rfl) (fun b => if b = a then 1 else 0)

theorem proj_ne_zero (X : ToricCode) (a : X.X.ι) : proj X a ≠ 0 := fun h => by
  have h' := congrArg (fun f : X ⟶ X => f.1 a a) h
  change (if id a = a then (if a = a then (1 : ℂ) else 0) else 0) = (0 : X.X ⟶ X.X) a a at h'
  rw [HMat.zero_apply'] at h'
  simp at h'

theorem proj_comp_eq_zero {X Y : ToricCode} (hY : eLine Y) (a : X.X.ι) (ha : (X.deg a).2 ≠ 0)
    (f : X ⟶ Y) : proj X a ≫ f = 0 := by
  apply Subtype.ext
  apply HMat.hom_ext
  intro b c
  change (HMat.wperm id (fun b => if b = a then (1 : ℂ) else 0) ≫ f.1) b c =
    (0 : X.X ⟶ Y.X) b c
  rw [HMat.zero_apply', HMat.wperm_comp_apply]
  by_cases hb : b = a
  · subst hb
    have hz : f.1 b c = 0 := GMat.hom_zero f (fun h => ha ((congrArg _root_.Prod.snd h).trans (hY c)))
    exact mul_eq_zero_of_right _ hz
  · simp [hb]

/-- `⟨e⟩` is a fusion subcategory of the toric code: it contains the unit object and is closed
under tensor products, binary direct sums and direct summands; and so is its centralizer. -/
theorem toricCode_eLine_isFusion :
    (eLine.IsMonoidal ∧ eLine.IsClosedUnderBinaryProducts ∧ eLine.IsStableUnderRetracts) ∧
      (centralizer eLine).IsMonoidal ∧ (centralizer eLine).IsClosedUnderBinaryProducts ∧
        (centralizer eLine).IsStableUnderRetracts := by
  have h : eLine.IsMonoidal ∧ eLine.IsClosedUnderBinaryProducts ∧ eLine.IsStableUnderRetracts := by
    refine ⟨{ prop_unit := fun _ => rfl
              prop_tensor := fun X Y hX hY p => ?_ }, ⟨fun X => ?_⟩, ⟨fun {X Y} r hY a => ?_⟩⟩
    · change (X.deg p.1 + Y.deg p.2).2 = 0
      rw [Prod.snd_add, hX p.1, hY p.2, add_zero]
    · rintro ⟨L⟩ a
      by_contra ha
      refine proj_ne_zero X a (L.isLimit.hom_ext fun j => ?_)
      rw [proj_comp_eq_zero (L.prop_diag_obj j) a ha, Limits.zero_comp]
    · by_contra ha
      refine proj_ne_zero X a ?_
      rw [← Category.comp_id (proj X a), ← r.retract, ← Category.assoc,
        proj_comp_eq_zero hY a ha, Limits.zero_comp]
  refine ⟨h, ?_⟩
  rw [toricCode_centralizer_eLine]
  exact h

end CenterUnitarySanity.ToricCodeFusion

end CategoryTheory
