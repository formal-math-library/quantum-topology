/-
The Hochschild complex of a linear category as a functor of the bimodule of coefficients.
-/
import Canon.CategoryTheory.Linear.HochschildComplex
import Mathlib.Algebra.Exact.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

/-!
# Hochschild chains as a functor of the coefficients

A map of bimodules `f : M ⟶ M'` maps the first factor of each chain.  It gives a functor of the
square-zero extensions, so it commutes with the faces and with the differential.  Over a field
the chains are exact in the bimodule, and over any ring they are additive in it.

## Main results

* `CategoryTheory.Hochschild.coeffMap`, `coeffDifferential_coeffMap`: the map of chains and its
  commutation with the differentials.
* `CategoryTheory.Hochschild.coeffMap_injective`, `coeffMap_surjective`, `coeffMap_exact`:
  exactness over a field.
* `CategoryTheory.Hochschild.coeffMap_prod_bijective`: additivity.
-/

open Function TensorProduct DirectSum Opposite

universe u v w w'

noncomputable section

namespace CategoryTheory.Hochschild

open Classical

open ArrowWord (mk)

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {M M' M'' : C ⥤ Cᵒᵖ ⥤ ModuleCat.{w'} k}

/-- The map of chains of a map of bimodules: it maps the first factor. -/
def coeffMap (f : M ⟶ M') (m : ℕ) : CoeffChains k M m →ₗ[k] CoeffChains k M' m :=
  DirectSum.lmap fun c => LinearMap.rTensor _ ((f.app (c 0)).app (op (c (0 + 1)))).hom

/-- The map of chains on a generating chain. -/
theorem coeffMap_coeff (f : M ⟶ M') {m : ℕ} (c : Fin (m + 1) → C)
    (x : (M.obj (c 0)).obj (op (c (0 + 1)))) (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) :
    coeffMap k f m (coeff k M c x a) =
      coeff k M' c ((f.app (c 0)).app (op (c (0 + 1))) x) a := by
  simp [coeffMap, coeff]

/-- The map of chains of the identity. -/
theorem coeffMap_id (m : ℕ) : coeffMap k (𝟙 M) m = LinearMap.id := by
  refine DirectSum.linearMap_ext k fun c => TensorProduct.ext' fun x t => ?_
  simp [coeffMap]

/-- The map of chains of a composite. -/
theorem coeffMap_comp (f : M ⟶ M') (g : M' ⟶ M'') (m : ℕ) :
    coeffMap k (f ≫ g) m = coeffMap k g m ∘ₗ coeffMap k f m := by
  refine DirectSum.linearMap_ext k fun c => TensorProduct.ext' fun x t => ?_
  simp [coeffMap]

/-- The map of chains of a sum. -/
theorem coeffMap_add (f g : M ⟶ M') (m : ℕ) :
    coeffMap k (f + g) m = coeffMap k f m + coeffMap k g m := by
  refine DirectSum.linearMap_ext k fun c => TensorProduct.ext' fun x t => ?_
  simp [coeffMap]

/-- The map of chains of zero. -/
theorem coeffMap_zero (m : ℕ) : coeffMap k (0 : M ⟶ M') m = 0 := by
  refine DirectSum.linearMap_ext k fun c => TensorProduct.ext' fun x t => ?_
  simp [coeffMap]

variable [Linear.IsBimodule k M] [Linear.IsBimodule k M']

/-- The functor of square-zero extensions of a map of bimodules. -/
def extensionFunctor (f : M ⟶ M') : Extension k M ⥤ Extension k M' where
  obj X := Extension.mk X.base
  map {X Y} g := (g.1, (f.app Y.base).app (op X.base) g.2)
  map_id X := Prod.ext rfl (map_zero _)
  map_comp {X Y Z} g h := Prod.ext rfl <| by
    show (f.app Z.base).app (op X.base)
        ((M.map h.1).app (op X.base) g.2 + (M.obj Z.base).map g.1.op h.2) =
      (M'.map h.1).app (op X.base) ((f.app Y.base).app (op X.base) g.2) +
        (M'.obj Z.base).map g.1.op ((f.app Z.base).app (op Y.base) h.2)
    rw [map_add]
    exact congrArg₂ (· + ·)
      (ConcreteCategory.congr_hom (congrArg (fun η => η.app (op X.base)) (f.naturality h.1)) g.2 :)
      (ConcreteCategory.congr_hom ((f.app Z.base).naturality g.1.op) h.2 :)

/-- The word in `C + M'` of a word in `C + M`. -/
def mapWord (f : M ⟶ M') : ArrowWord (Extension k M) → ArrowWord (Extension k M')
  | .one => .one
  | .zero => .zero
  | .of g => .of ((extensionFunctor k f).mapArrow.obj g)

omit [Preadditive C] [Linear k C] [Linear.IsBimodule k M] [Linear.IsBimodule k M'] in
/-- The map of words of one morphism. -/
theorem mapWord_mk (f : M ⟶ M') {X Y : Extension k M} (g : X ⟶ Y) :
    mapWord k f (mk g) = mk ((extensionFunctor k f).map g) := rfl

omit [Preadditive C] [Linear k C] [Linear.IsBimodule k M] [Linear.IsBimodule k M'] in
/-- The map of words is multiplicative. -/
theorem mapWord_mul (f : M ⟶ M') (a b : ArrowWord (Extension k M)) :
    mapWord k f (a * b) = mapWord k f a * mapWord k f b := by
  match a, b with
  | .one, _ => rfl
  | .zero, .one => rfl
  | .zero, .zero => rfl
  | .zero, .of _ => rfl
  | .of _, .one => rfl
  | .of _, .zero => rfl
  | .of g, .of h =>
    obtain ⟨X, Y, g⟩ := g
    obtain ⟨X', Y', h⟩ := h
    show mapWord k f (mk g * mk h) =
      mk ((extensionFunctor k f).map g) * mk ((extensionFunctor k f).map h)
    by_cases e : Y = X'
    · subst e
      rw [ArrowWord.mk_mul_mk, ArrowWord.mk_mul_mk, mapWord_mk, Functor.map_comp]
    · have e' : (extensionFunctor k f).obj Y ≠ (extensionFunctor k f).obj X' := fun h =>
        e (congrArg (fun A : Extension k M' => (Extension.mk A.base : Extension k M)) h)
      show mapWord k f (ArrowWord.mul (.of (Arrow.mk g)) (.of (Arrow.mk h))) =
        ArrowWord.mul (.of _) (.of _)
      simp [ArrowWord.mul, e, e', mapWord]

omit [Preadditive C] [Linear k C] [Linear.IsBimodule k M] [Linear.IsBimodule k M'] in
/-- The map of words commutes with the faces. -/
theorem faceWord_mapWord (f : M ⟶ M') (N j l : ℕ) (e : ℕ → ArrowWord (Extension k M)) :
    faceWord N j (fun p => mapWord k f (e p)) l = mapWord k f (faceWord N j e l) := by
  unfold faceWord
  split_ifs <;> simp only [mergeWord, closeWord] <;> split_ifs <;> simp [mapWord_mul]

variable {m : ℕ}

/-- A face commutes with the maps of chains. -/
theorem fromExtension_face_coeffMap (f : M ⟶ M') (j : Fin (m + 2)) (c : Fin (m + 2) → C)
    (x : (M.obj (c 0)).obj (op (c (0 + 1))))
    (a : ∀ i : Fin (m + 1), c (i.succ + 1) ⟶ c i.succ) :
    fromExtension k M' m (face k (Extension k M') j
        (toExtension k M' (m + 1) (coeffMap k f (m + 1) (coeff k M c x a)))) =
      coeffMap k f m (fromExtension k M m (face k (Extension k M) j
        (toExtension k M (m + 1) (coeff k M c x a)))) := by
  rw [coeffMap_coeff, toExtension_coeff, toExtension_coeff]
  set cE : Fin (m + 2) → Extension k M := fun i => (Extension.mk (c i))
  set aE : ∀ i, cE (i + 1) ⟶ cE i :=
    Fin.cons ((0, x) : cE (0 + 1) ⟶ cE 0) fun i => (a i, 0)
  have hmap : (Fin.cons ((0, (f.app (c 0)).app (op (c (0 + 1))) x) :
      (Extension.mk (c (0 + 1)) : Extension k M') ⟶ (Extension.mk (c 0))) fun i => (a i, 0) :
      ∀ i, (Extension.mk (c (i + 1)) : Extension k M') ⟶ (Extension.mk (c i))) =
      fun i => (extensionFunctor k f).map (aE i) := by
    funext i
    refine Fin.cases rfl (fun p => ?_) i
    exact Prod.ext rfl (map_zero _).symm
  rw [hmap]
  obtain ⟨c₁, a₁, e₁, hw₁⟩ := face_of k j cE aE
  obtain ⟨c₂, a₂, e₂, hw₂⟩ := face_of k j (fun i => (Extension.mk (c i) : Extension k M'))
    (fun i => (extensionFunctor k f).map (aE i))
  have hw : of k c₂ a₂ = of k (fun i => (extensionFunctor k f).obj (c₁ i))
      (fun i => (extensionFunctor k f).map (a₁ i)) := by
    refine of_ext k fun l => ?_
    rw [hw₂, ← mapWord_mk, hw₁, ← faceWord_mapWord]
    congr 1
    funext p
    simp only [word]
    split_ifs <;> rfl
  erw [e₁, e₂]
  rw [hw, fromExtension_of, fromExtension_of, coeffMap_coeff]
  rfl

/-- The map of chains commutes with the differentials. -/
theorem coeffDifferential_coeffMap (f : M ⟶ M') (m : ℕ) :
    coeffDifferential k M' m ∘ₗ coeffMap k f (m + 1) =
      coeffMap k f m ∘ₗ coeffDifferential k M m := by
  refine DirectSum.linearMap_ext k fun c => TensorProduct.ext' fun x t => ?_
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    rw [TensorProduct.tmul_smul, map_smul, map_smul]
    congr 1
    show fromExtension k M' m (differential k (Extension k M') m
        (toExtension k M' (m + 1) (coeffMap k f (m + 1) (coeff k M c x a)))) =
      coeffMap k f m (fromExtension k M m (differential k (Extension k M) m
        (toExtension k M (m + 1) (coeff k M c x a))))
    simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      fromExtension_face_coeffMap]
  | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]

omit [Linear.IsBimodule k M] [Linear.IsBimodule k M'] in
/-- Additivity: the chains of a biproduct of bimodules are pairs of chains. -/
theorem coeffMap_prod_bijective (i₁ : M ⟶ M'') (i₂ : M' ⟶ M'') (p₁ : M'' ⟶ M) (p₂ : M'' ⟶ M')
    (h₁ : i₁ ≫ p₁ = 𝟙 M) (h₂ : i₂ ≫ p₂ = 𝟙 M') (h₁₂ : i₁ ≫ p₂ = 0) (h₂₁ : i₂ ≫ p₁ = 0)
    (h : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 M'') (m : ℕ) :
    Bijective ((coeffMap k p₁ m).prod (coeffMap k p₂ m)) := by
  refine bijective_iff_has_inverse.2
    ⟨(coeffMap k i₁ m).coprod (coeffMap k i₂ m), fun z => ?_, fun z => ?_⟩
  · have := LinearMap.congr_fun (coeffMap_add k (p₁ ≫ i₁) (p₂ ≫ i₂) m) z
    rw [h, coeffMap_id, coeffMap_comp, coeffMap_comp] at this
    simpa using this.symm
  · obtain ⟨a, b⟩ := z
    have hh : ∀ {A B D : C ⥤ Cᵒᵖ ⥤ ModuleCat.{w'} k} (f : A ⟶ B) (g : B ⟶ D) (e : A ⟶ D)
        (z : CoeffChains k A m), f ≫ g = e → coeffMap k g m (coeffMap k f m z) = coeffMap k e m z :=
      fun f g e z h => by rw [← h, coeffMap_comp]; rfl
    refine Prod.ext ?_ ?_ <;>
      simp [hh _ _ _ _ h₁, hh _ _ _ _ h₂, hh _ _ _ _ h₁₂, hh _ _ _ _ h₂₁, coeffMap_id,
        coeffMap_zero]

end CategoryTheory.Hochschild

namespace CategoryTheory.Hochschild

open Classical

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {M M' M'' : C ⥤ Cᵒᵖ ⥤ ModuleCat.{w'} k}

/-- Over a field an objectwise injective map of bimodules is injective on chains. -/
theorem coeffMap_injective (f : M ⟶ M')
    (hf : ∀ X Y : C, Injective ((f.app Y).app (op X))) (m : ℕ) :
    Injective (coeffMap k f m) :=
  (DirectSum.lmap_injective _).2 fun _ =>
    Module.Flat.rTensor_preserves_injective_linearMap _ (hf _ _)

/-- An objectwise surjective map of bimodules is surjective on chains. -/
theorem coeffMap_surjective (g : M' ⟶ M'')
    (hg : ∀ X Y : C, Surjective ((g.app Y).app (op X))) (m : ℕ) :
    Surjective (coeffMap k g m) :=
  (DirectSum.lmap_surjective _).2 fun _ => LinearMap.rTensor_surjective _ (hg _ _)

/-- A direct sum of exact pairs of linear maps is exact. -/
theorem lmap_exact {R : Type*} [Ring R] {ι : Type*} {A B D : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Module R (B i)] [∀ i, AddCommGroup (D i)] [∀ i, Module R (D i)]
    (f : ∀ i, A i →ₗ[R] B i) (g : ∀ i, B i →ₗ[R] D i) (h : ∀ i, Exact (f i) (g i)) :
    Exact (DirectSum.lmap f) (DirectSum.lmap g) := by
  intro z
  constructor
  · intro hz
    have hy : ∀ i, ∃ y, f i y = z i := fun i => (h i (z i)).1 (DFunLike.congr_fun hz i :)
    choose y hy using hy
    refine ⟨DFinsupp.mk z.support fun i => y i, DFinsupp.ext fun i => ?_⟩
    rw [DirectSum.lmap_apply]
    by_cases hs : i ∈ z.support
    · rw [DFinsupp.mk_of_mem hs]
      exact hy i
    · rw [DFinsupp.mk_of_notMem hs, map_zero, DFinsupp.notMem_support_iff.1 hs]
  · rintro ⟨y, rfl⟩
    exact DFinsupp.ext fun i => (h i).apply_apply_eq_zero (y i)

/-- Over a field an objectwise exact pair of maps of bimodules is exact on chains. -/
theorem coeffMap_exact (f : M ⟶ M') (g : M' ⟶ M'')
    (h : ∀ X Y : C, Exact ((f.app Y).app (op X)).hom ((g.app Y).app (op X)).hom) (m : ℕ) :
    Exact (coeffMap k f m) (coeffMap k g m) :=
  lmap_exact _ _ fun c => Module.Flat.rTensor_exact _ (h (c (0 + 1)) (c 0))

end CategoryTheory.Hochschild
