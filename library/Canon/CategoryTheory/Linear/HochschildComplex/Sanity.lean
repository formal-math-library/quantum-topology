import Canon.CategoryTheory.Linear.HochschildComplex
import Canon.Lemmas.CategoryTheory.HochschildCoeff
import Canon.Lemmas.CategoryTheory.HochschildFree
import Canon.Lemmas.CategoryTheory.HochschildSelf
import Canon.Lemmas.Checks.HochschildNormalized
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Tests for the Hochschild complex of a linear category

The complex is additive and exact in the bimodule of coefficients, and acyclic in positive
degrees for a free bimodule, whose homology of degree zero is `C(p, q)` by composition.  The
differential is `u ⊗ f ↦ u f - f u` and `u ⊗ g ⊗ f ↦ u g ⊗ f - u ⊗ g f + f u ⊗ g`, so the homology
of degree zero is the sum of the `M(x, x)` modulo the `u f - f u`, for an algebra the coinvariants
of the bimodule.  For the bimodule `ℚ` over `ℚ × ℚ` with the two projections as actions they
vanish.  The chains with an identity after the first entry can be divided out: the normalised
complex has the same homology.

An algebra is a linear category with one object.  With coefficients in itself the differential is
`a ⊗ b ↦ a b - b a` and `a ⊗ b ⊗ c ↦ a b ⊗ c - a ⊗ b c + c a ⊗ b`, in every degree the alternating
sum of the products of neighbours; multiplying out the entries sends the latter to `c a b`.  So over the `2 × 2` matrices the differential does not vanish, and
over a commutative algebra it vanishes in degree one.  The homology of degree zero of a
commutative algebra is the algebra and that of degree one its module of Kaehler differentials.
The homology of degree zero of the `2 × 2` matrices is the field by the trace, and the ground ring
has no homology in positive degrees.
-/

noncomputable section

namespace CategoryTheory.HochschildComplexSanity

open Hochschild Classical CategoryTheory.Limits

section General

open DirectSum

variable (k : Type) [CommRing k] {C : Type} [Category.{0} C] [Preadditive C] [Linear k C]

/-- The entries `g ⊗ f` at the objects `x`, `y`. -/
def pairEntries {x y : C} (f : x ⟶ y) (g : y ⟶ x) :
    ∀ i : Fin 2, ![x, y] (i + 1) ⟶ ![x, y] i :=
  Fin.cons g (Fin.cons f finZeroElim)

/-- The entry of a chain of degree zero. -/
def loopEntry {x : C} (f : x ⟶ x) : ∀ i : Fin 1, ![x] (i + 1) ⟶ ![x] i :=
  Fin.cons f finZeroElim

/-- The differential of a pair of opposite morphisms. -/
theorem differential_pair {x y : C} (f : x ⟶ y) (g : y ⟶ x) :
    differential k C 0 (Hochschild.of k ![x, y] (pairEntries f g)) =
      of k ![x] (loopEntry (f ≫ g)) -
        of k ![y] (loopEntry (g ≫ f)) := by
  have h₀ : face k C 0 (of k ![x, y] (pairEntries f g)) =
      of k ![x] (loopEntry (f ≫ g)) := by
    obtain ⟨c', a', h, hw⟩ := face_of k 0 ![x, y] (pairEntries f g)
    rw [h]
    refine of_ext k fun i => ?_
    fin_cases i
    simp [hw, faceWord, mergeWord, word, pairEntries, loopEntry]
    exact ArrowWord.mk_mul_mk _ _
  have h₁ : face k C 1 (of k ![x, y] (pairEntries f g)) =
      of k ![y] (loopEntry (g ≫ f)) := by
    obtain ⟨c', a', h, hw⟩ := face_of k 1 ![x, y] (pairEntries f g)
    rw [h]
    refine of_ext k fun i => ?_
    fin_cases i
    simp [hw, faceWord, closeWord, word, pairEntries, loopEntry]
    exact ArrowWord.mk_mul_mk _ _
  simp [differential, Fin.sum_univ_two, h₀, h₁, sub_eq_add_neg]

/-- The entries `h ⊗ g ⊗ f` at the objects `x`, `y`, `z`. -/
def tripleEntries {x y z : C} (h : y ⟶ x) (g : z ⟶ y) (f : x ⟶ z) :
    ∀ i : Fin 3, ![x, y, z] (i + 1) ⟶ ![x, y, z] i :=
  Fin.cons h (Fin.cons g (Fin.cons f finZeroElim))

/-- The differential of a string of three morphisms. -/
theorem differential_triple {x y z : C} (h : y ⟶ x) (g : z ⟶ y) (f : x ⟶ z) :
    differential k C 1 (Hochschild.of k ![x, y, z] (tripleEntries h g f)) =
      of k ![x, z] (pairEntries f (g ≫ h)) - of k ![x, y] (pairEntries (f ≫ g) h) +
        of k ![z, y] (pairEntries g (h ≫ f)) := by
  have h₀ : face k C 0 (of k ![x, y, z] (tripleEntries h g f)) =
      of k ![x, z] (pairEntries f (g ≫ h)) := by
    obtain ⟨c', a', e, hw⟩ := face_of k 0 ![x, y, z] (tripleEntries h g f)
    rw [e]
    refine of_ext k fun i => ?_
    fin_cases i <;> simp [hw, faceWord, mergeWord, word, pairEntries, tripleEntries]
    · exact ArrowWord.mk_mul_mk _ _
    · rfl
  have h₁ : face k C 1 (of k ![x, y, z] (tripleEntries h g f)) =
      of k ![x, y] (pairEntries (f ≫ g) h) := by
    obtain ⟨c', a', e, hw⟩ := face_of k 1 ![x, y, z] (tripleEntries h g f)
    rw [e]
    refine of_ext k fun i => ?_
    fin_cases i <;> simp [hw, faceWord, mergeWord, word, pairEntries, tripleEntries]
    · rfl
    · exact ArrowWord.mk_mul_mk _ _
  have h₂ : face k C 2 (of k ![x, y, z] (tripleEntries h g f)) =
      of k ![z, y] (pairEntries g (h ≫ f)) := by
    obtain ⟨c', a', e, hw⟩ := face_of k 2 ![x, y, z] (tripleEntries h g f)
    rw [e]
    refine of_ext k fun i => ?_
    fin_cases i <;> simp [hw, faceWord, closeWord, word, pairEntries, tripleEntries]
    · exact ArrowWord.mk_mul_mk _ _
    · rfl
  simp [differential, Fin.sum_univ_three, h₀, h₁, h₂, sub_eq_add_neg]

/-! ### Coefficients in a bimodule -/

open Opposite

variable (M : C ⥤ Cᵒᵖ ⥤ ModuleCat.{0} k) [Linear.IsBimodule k M]

/-- A chain with coefficients is the part in which its string in `C + M` lies. -/
theorem fromExtension_toExtension {m : ℕ} :
    fromExtension k M m ∘ₗ toExtension k M m = LinearMap.id := by
  refine DirectSum.linearMap_ext k fun c => TensorProduct.ext' fun x t => ?_
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    rw [TensorProduct.tmul_smul, map_smul, map_smul]
    congr 1
    show fromExtension k M m (toExtension k M m (coeff k M c x a)) = coeff k M c x a
    rw [toExtension_coeff, fromExtension_of]
    rfl
  | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]

/-- The chain `u` of degree zero at the object `x`, for `u ∈ M(x, x)`. -/
def chain₀ {x : C} (u : (M.obj x).obj (op x)) : CoeffChains k M 0 :=
  coeff k M ![x] u finZeroElim

/-- The chain `u ⊗ f` of degree one, for `u ∈ M(y, x)` and `f : x ⟶ y`. -/
def chain₁ {x y : C} (u : (M.obj x).obj (op y)) (f : x ⟶ y) : CoeffChains k M 1 :=
  coeff k M ![x, y] u (Fin.cons f finZeroElim)

/-- The chain `u ⊗ g ⊗ f` of degree two, for `u ∈ M(y, x)`, `g : z ⟶ y` and `f : x ⟶ z`. -/
def chain₂ {x y z : C} (u : (M.obj x).obj (op y)) (g : z ⟶ y) (f : x ⟶ z) : CoeffChains k M 2 :=
  coeff k M ![x, y, z] u (Fin.cons g (Fin.cons f finZeroElim))

/-- The complex is the complex of the chains with coefficients and their differential. -/
theorem hochschildComplex_d (m : ℕ) :
    (Linear.hochschildComplexWith k M).d (m + 1) m = ModuleCat.ofHom (coeffDifferential k M m) :=
  (ChainComplex.of_d (fun m => ModuleCat.of k (CoeffChains k M m))
    (fun m => ModuleCat.ofHom (coeffDifferential k M m)) m :)

/-- A morphism of `C` in the extension. -/
def inC {x y : C} (f : x ⟶ y) : (Extension.mk x : Extension k M) ⟶ Extension.mk y := (f, 0)

/-- An element of `M` in the extension. -/
def inM {x y : C} (u : (M.obj y).obj (op x)) :
    (Extension.mk x : Extension k M) ⟶ Extension.mk y := (0, u)

/-- The differential with coefficients in degree one is `u ⊗ f ↦ u f - f u`. -/
theorem coeffDifferential_one {x y : C} (u : (M.obj x).obj (op y)) (f : x ⟶ y) :
    coeffDifferential k M 0 (chain₁ k M u f) =
      chain₀ k M ((M.obj x).map f.op u) - chain₀ k M ((M.map f).app (op y) u) := by
  let E := Extension k M
  have e : toExtension k M 1 (chain₁ k M u f) = of k ![(Extension.mk x : E), Extension.mk y]
      (pairEntries (inC k M (x := x) (y := y) f) (inM k M (x := y) (y := x) u)) := by
    refine (toExtension_coeff k M ![x, y] u (Fin.cons f finZeroElim)).trans ?_
    refine of_ext k fun i => ?_
    fin_cases i <;> rfl
  have e₀ : ∀ {x : C} (v : (M.obj x).obj (op x)) (w : (Extension.mk x : E) ⟶ Extension.mk x),
      w = inM k M v →
      fromExtension k M 0 (of k ![(Extension.mk x : E)] (loopEntry w)) = chain₀ k M v := by
    rintro x v _ rfl
    refine Eq.trans (congrArg (fromExtension k M 0)
      (a₂ := toExtension k M 0 (chain₀ k M v)) ?_)
      (LinearMap.congr_fun (fromExtension_toExtension k M) (chain₀ k M v))
    refine Eq.trans ?_ (toExtension_coeff k M ![x] v finZeroElim).symm
    refine of_ext k fun i => ?_
    fin_cases i; rfl
  rw [coeffDifferential, LinearMap.comp_apply, LinearMap.comp_apply]
  have l₁ : (inC k M (x := x) (y := y) f) ≫ (inM k M (x := y) (y := x) u) =
      (inM k M (x := x) (y := x) ((M.obj x).map f.op u)) := by
    exact Prod.ext (by simp [Extension.comp_fst, inC, inM]) (by simp [Extension.comp_snd, inC, inM])
  have l₂ : (inM k M (x := y) (y := x) u) ≫ (inC k M (x := x) (y := y) f) =
      (inM k M (x := y) (y := y) ((M.map f).app (op y) u)) := by
    exact Prod.ext (by simp [Extension.comp_fst, inC, inM]) (by simp [Extension.comp_snd, inC, inM])
  rw [e, differential_pair, map_sub]
  exact congrArg₂ (· - ·) (e₀ _ _ l₁) (e₀ _ _ l₂)

/-- The first differential of the complex with coefficients is `u ⊗ f ↦ u f - f u`. -/
theorem hochschildComplexWith_d_one {x y : C} (u : (M.obj x).obj (op y)) (f : x ⟶ y) :
    ((Linear.hochschildComplexWith k M).d 1 0).hom (chain₁ k M u f) =
      (chain₀ k M ((M.obj x).map f.op u) - chain₀ k M ((M.map f).app (op y) u) :
        CoeffChains k M 0) := by
  rw [hochschildComplex_d]
  exact coeffDifferential_one k M u f

/-- The differential with coefficients in degree two is
`u ⊗ g ⊗ f ↦ u g ⊗ f - u ⊗ g f + f u ⊗ g`. -/
theorem coeffDifferential_two {x y z : C} (u : (M.obj x).obj (op y)) (g : z ⟶ y) (f : x ⟶ z) :
    coeffDifferential k M 1 (chain₂ k M u g f) =
      chain₁ k M ((M.obj x).map g.op u) f - chain₁ k M u (f ≫ g) +
        chain₁ k M ((M.map f).app (op y) u) g := by
  let E := Extension k M
  have e : toExtension k M 2 (chain₂ k M u g f) =
      of k ![(Extension.mk x : E), Extension.mk y, Extension.mk z]
        (tripleEntries (inM k M (x := y) (y := x) u) (inC k M (x := z) (y := y) g)
          (inC k M (x := x) (y := z) f)) := by
    refine (toExtension_coeff k M ![x, y, z] u (Fin.cons g (Fin.cons f finZeroElim))).trans ?_
    refine of_ext k fun i => ?_
    fin_cases i <;> rfl
  have e₁ : ∀ {x y : C} (v : (M.obj x).obj (op y)) (a : x ⟶ y)
      (w : (Extension.mk x : E) ⟶ Extension.mk y) (w' : (Extension.mk y : E) ⟶ Extension.mk x),
      w = inC k M a → w' = inM k M v → fromExtension k M 1
        (of k ![(Extension.mk x : E), Extension.mk y] (pairEntries w w')) = chain₁ k M v a := by
    rintro x y v a _ _ rfl rfl
    refine Eq.trans (congrArg (fromExtension k M 1)
      (a₂ := toExtension k M 1 (chain₁ k M v a)) ?_)
      (LinearMap.congr_fun (fromExtension_toExtension k M) (chain₁ k M v a))
    refine Eq.trans ?_ (toExtension_coeff k M ![x, y] v (Fin.cons a finZeroElim)).symm
    refine of_ext k fun i => ?_
    fin_cases i <;> rfl
  rw [coeffDifferential, LinearMap.comp_apply, LinearMap.comp_apply]
  have l₁ : (inC k M (x := z) (y := y) g) ≫ (inM k M (x := y) (y := x) u) =
      (inM k M (x := z) (y := x) ((M.obj x).map g.op u)) := by
    exact Prod.ext (by simp [Extension.comp_fst, inC, inM]) (by simp [Extension.comp_snd, inC, inM])
  have l₂ : (inC k M (x := x) (y := z) f) ≫ (inC k M (x := z) (y := y) g) =
      (inC k M (x := x) (y := y) (f ≫ g)) := by
    exact Prod.ext (by simp [Extension.comp_fst, inC]) (by simp [Extension.comp_snd, inC])
  have l₃ : (inM k M (x := y) (y := x) u) ≫ (inC k M (x := x) (y := z) f) =
      (inM k M (x := y) (y := z) ((M.map f).app (op y) u)) := by
    exact Prod.ext (by simp [Extension.comp_fst, inC, inM]) (by simp [Extension.comp_snd, inC, inM])
  rw [e, differential_triple, map_add, map_sub]
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (e₁ _ _ _ _ rfl l₁) (e₁ _ _ _ _ l₂ rfl))
    (e₁ _ _ _ _ rfl l₃)

omit [Linear.IsBimodule k M] in
/-- A map of bimodules gives a map of complexes. -/
theorem hochschildComplexWith_map [Linear.IsBimodule k M] {M' : C ⥤ Cᵒᵖ ⥤ ModuleCat.{0} k}
    [Linear.IsBimodule k M'] (φ : M ⟶ M') (m : ℕ) (z : CoeffChains k M (m + 1)) :
    ((Linear.hochschildComplexWith k M').d (m + 1) m).hom (coeffMap k φ (m + 1) z) =
      (coeffMap k φ m (((Linear.hochschildComplexWith k M).d (m + 1) m).hom z) :
        CoeffChains k M' m) := by
  rw [hochschildComplex_d, hochschildComplex_d]
  exact LinearMap.congr_fun (coeffDifferential_coeffMap k φ m) z

omit [Linear.IsBimodule k M] in
/-- **Additivity**: with coefficients in a biproduct the chains are pairs of chains. -/
theorem hochschildComplexWith_additive {M' M'' : C ⥤ Cᵒᵖ ⥤ ModuleCat.{0} k} (p : M ⟶ M')
    (q : M ⟶ M'') (i : M' ⟶ M) (j : M'' ⟶ M) (hip : i ≫ p = 𝟙 M') (hjq : j ≫ q = 𝟙 M'')
    (hiq : i ≫ q = 0) (hjp : j ≫ p = 0) (hsum : p ≫ i + q ≫ j = 𝟙 M) (m : ℕ) :
    Function.Bijective ((coeffMap k p m).prod (coeffMap k q m)) :=
  coeffMap_prod_bijective k i j p q hip hjq hiq hjp hsum m

end General

/-- **Exactness**: over a field a short exact sequence of bimodules gives short exact sequences of
chains. -/
theorem hochschildComplexWith_exact {K : Type} [Field K] {C : Type} [Category.{0} C]
    [Preadditive C] [Linear K C] {M' M M'' : C ⥤ Cᵒᵖ ⥤ ModuleCat.{0} K} (f : M' ⟶ M) (g : M ⟶ M'')
    (hf : ∀ X Y, Function.Injective ((f.app Y).app (Opposite.op X)).hom)
    (hg : ∀ X Y, Function.Surjective ((g.app Y).app (Opposite.op X)).hom)
    (hfg : ∀ X Y, Function.Exact ((f.app Y).app (Opposite.op X)).hom
      ((g.app Y).app (Opposite.op X)).hom) (m : ℕ) :
    Function.Injective (coeffMap K f m) ∧ Function.Exact (coeffMap K f m) (coeffMap K g m) ∧
      Function.Surjective (coeffMap K g m) :=
  ⟨coeffMap_injective K f hf m, coeffMap_exact K f g hfg m, coeffMap_surjective K g hg m⟩

/-- **Acyclicity**: with coefficients in a free bimodule, such as `C ⊗ C` at a pair of objects,
the complex is exact in positive degrees. -/
theorem hochschildComplexWith_free_exact {k : Type} [CommRing k] {C : Type} [Category.{0} C]
    [Preadditive C] [Linear k C] (p q : C) (m : ℕ) :
    Function.Exact ((Linear.hochschildComplexWith k (freeBimodule k p q)).d (m + 2) (m + 1)).hom
      ((Linear.hochschildComplexWith k (freeBimodule k p q)).d (m + 1) m).hom := by
  rw [hochschildComplex_d, hochschildComplex_d]
  exact free_exact k p q m

section FreeDegreeZero

open DirectSum Opposite

variable {k : Type} [CommRing k] {C : Type} [Category.{0} C] [Preadditive C] [Linear k C] (p q : C)

/-- The composition `u ⊗ v ↦ u ≫ v` on the chains of degree zero with free coefficients. -/
def freeAugment : CoeffChains k (freeBimodule k p q) 0 →ₗ[k] (p ⟶ q) :=
  DirectSum.toModule k _ _ fun c => TensorProduct.lift
    ((LinearMap.lsmul k (p ⟶ q) ∘ₗ (PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap).flip ∘ₗ
      TensorProduct.lift (LinearMap.mk₂ k
        (fun (u : p ⟶ c 0) (v : c (0 + 1) ⟶ q) =>
          u ≫ eqToHom (congrArg c (Subsingleton.elim (α := Fin 1) _ _)) ≫ v)
        (fun u u' v => Preadditive.add_comp _ _ _ _ _ _)
        (fun r u v => Linear.smul_comp _ _ _ _ _ _)
        (fun u v v' => by simp) (fun r u v => by simp)))

/-- The element `h ⊗ 𝟙` at the object `q`, as a chain of degree zero. -/
def freeUnitChain : (p ⟶ q) →ₗ[k] CoeffChains k (freeBimodule k p q) 0 :=
  DirectSum.lof k _ _ ![q] ∘ₗ
    (TensorProduct.mk k _ _).flip (PiTensorProduct.tprod k finZeroElim) ∘ₗ
      (freeTmul k p q (X := q) (Y := q)).flip (𝟙 q)

/-- It composes. -/
theorem freeAugment_chain₀ {x : C} (u : p ⟶ x) (v : x ⟶ q) :
    freeAugment p q (chain₀ k (freeBimodule k p q) (x := x) (freeTmul k p q u v)) = u ≫ v := by
  refine (DirectSum.toModule_lof k _ _).trans ?_
  refine (TensorProduct.lift.tmul _ _).trans ?_
  refine (congrArg₂ (fun (r : k) (h : p ⟶ q) => r • h)
    (PiTensorProduct.isEmptyEquiv_apply_tprod _ _) (TensorProduct.lift.tmul _ _)).trans ?_
  refine (one_smul k _).trans ?_
  show u ≫ eqToHom _ ≫ v = u ≫ v
  exact congrArg (u ≫ ·) (Category.id_comp v)

/-- The element `h ⊗ 𝟙` at `q`, as a chain. -/
theorem freeUnitChain_apply (h : p ⟶ q) :
    freeUnitChain p q h = chain₀ k (freeBimodule k p q) (x := q) (freeTmul k p q h (𝟙 q)) :=
  rfl

/-- The first differential on a generating chain. -/
theorem coeffDifferential_free_one {x y : C} (u : p ⟶ x) (v : y ⟶ q) (f : x ⟶ y) :
    coeffDifferential k (freeBimodule k p q) 0
        (chain₁ k (freeBimodule k p q) (freeTmul k p q u v) f) =
      chain₀ k (freeBimodule k p q) (freeTmul k p q u (f ≫ v)) -
        chain₀ k (freeBimodule k p q) (freeTmul k p q (u ≫ f) v) :=
  coeffDifferential_one k (freeBimodule k p q) (freeTmul k p q u v) f

/-- Composition kills boundaries. -/
theorem freeAugment_comp_coeffDifferential :
    freeAugment p q ∘ₗ coeffDifferential k (freeBimodule k p q) 0 = 0 := by
  refine DirectSum.linearMap_ext k fun c => TensorProduct.ext' fun w t => ?_
  induction t using PiTensorProduct.induction_on with
  | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
  | smul_tprod r a =>
    rw [TensorProduct.tmul_smul, map_smul, map_smul]
    congr 1
    obtain ⟨x, y, rfl⟩ : ∃ x y, c = ![x, y] :=
      ⟨c 0, c 1, funext fun i => by fin_cases i <;> rfl⟩
    rw [show a = Fin.cons (a 0) finZeroElim from funext fun i => by fin_cases i; rfl]
    induction w using TensorProduct.induction_on with
    | zero => erw [TensorProduct.zero_tmul, map_zero, map_zero]
    | add v v' hv hv' =>
      erw [TensorProduct.add_tmul, map_add, map_add]
      exact congrArg₂ _ hv hv'
    | tmul u v =>
      refine Eq.trans (congrArg (freeAugment p q)
        (coeffDifferential_free_one p q (x := x) (y := y) u v (a 0))) ?_
      exact (map_sub _ _ _).trans ((congrArg₂ (· - ·) (freeAugment_chain₀ p q (x := x) _ _)
        (freeAugment_chain₀ p q (x := y) _ _)).trans (sub_eq_zero.2 (Category.assoc _ _ _).symm))

/-- A chain and the chain of its composite differ by a boundary. -/
theorem sub_freeUnitChain_mem_range (z : CoeffChains k (freeBimodule k p q) 0) :
    z - freeUnitChain p q (freeAugment p q z) ∈
      LinearMap.range (coeffDifferential k (freeBimodule k p q) 0) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z z' hz hz' =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hz hz'
  | of c z =>
    rw [← DirectSum.lof_eq_of k]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' =>
      rw [map_add, map_add, map_add, add_sub_add_comm]
      exact add_mem hz hz'
    | tmul w t =>
      induction t using PiTensorProduct.induction_on with
      | add s t hs ht =>
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, add_sub_add_comm]
        exact add_mem hs ht
      | smul_tprod r a =>
        rw [TensorProduct.tmul_smul, map_smul, map_smul, map_smul]
        refine Eq.mpr (congrArg (· ∈ _) (smul_sub r _ _).symm) (Submodule.smul_mem _ r ?_)
        obtain ⟨x, rfl⟩ : ∃ x, c = ![x] := ⟨c 0, funext fun i => by fin_cases i; rfl⟩
        rw [show a = finZeroElim from funext fun i => i.elim0]
        induction w using TensorProduct.induction_on with
        | zero => 
          erw [TensorProduct.zero_tmul, map_zero, map_zero, sub_self]
          exact zero_mem _
        | add v v' hv hv' =>
          erw [TensorProduct.add_tmul, map_add, map_add, map_add, add_sub_add_comm]
          exact add_mem hv hv'
        | tmul u v =>
          show chain₀ k (freeBimodule k p q) (x := x) (freeTmul k p q u v) -
            freeUnitChain p q (freeAugment p q
              (chain₀ k (freeBimodule k p q) (x := x) (freeTmul k p q u v))) ∈ _
          exact ⟨chain₁ k (freeBimodule k p q) (x := x) (y := q) (freeTmul k p q u (𝟙 q)) v,
            (coeffDifferential_free_one p q (x := x) (y := q) u (𝟙 q) v).trans
              (congrArg₂ (· - ·) (congrArg (fun w => chain₀ k (freeBimodule k p q) (x := x)
                  (freeTmul k p q u w)) (Category.comp_id v))
                ((congrArg (freeUnitChain p q) (freeAugment_chain₀ p q (x := x) u v)).trans
                  (freeUnitChain_apply p q _)).symm)⟩

/-- **The homology of degree zero of a free bimodule**: composition maps its chains of degree zero
onto `C(p, q)`, with kernel the image of the first differential. -/
theorem hochschildComplexWith_free_homology_zero :
    Function.Exact ((Linear.hochschildComplexWith k (freeBimodule k p q)).d 1 0).hom
        (freeAugment (k := k) p q) ∧ Function.Surjective (freeAugment (k := k) p q) := by
  refine ⟨?_, fun h => ⟨freeUnitChain p q h, by
    rw [freeUnitChain_apply, freeAugment_chain₀, Category.comp_id]⟩⟩
  rw [hochschildComplex_d]
  refine fun (z : CoeffChains k (freeBimodule k p q) 0) => ⟨fun hz => ?_, fun ⟨w, hw⟩ =>
    hw ▸ LinearMap.congr_fun (freeAugment_comp_coeffDifferential p q) w⟩
  obtain ⟨w, hw⟩ := sub_freeUnitChain_mem_range p q z
  exact ⟨w, hw.trans ((congrArg (z - freeUnitChain p q ·) hz).trans
    ((congrArg (z - ·) (map_zero _)).trans (sub_zero z)))⟩

end FreeDegreeZero

section SeveralObjects

open Opposite DirectSum TensorProduct

variable (k : Type) [CommRing k] {C : Type} [Category.{0} C] [Preadditive C] [Linear k C]
  (M : C ⥤ Cᵒᵖ ⥤ ModuleCat.{0} k)

/-- The chains of degree one are sums of the `u ⊗ f`. -/
theorem span_chain₁ : Submodule.span k {z | ∃ (x y : C) (u : (M.obj x).obj (op y)) (f : x ⟶ y),
    chain₁ k M u f = z} = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z => ?_
  induction z using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add u v hu hv => exact add_mem hu hv
  | of c z =>
    obtain ⟨x, y, rfl⟩ : ∃ x y, c = ![x, y] :=
      ⟨c 0, c 1, funext fun i => by fin_cases i <;> rfl⟩
    rw [← DirectSum.lof_eq_of k]
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
    | tmul v t =>
      induction t using PiTensorProduct.induction_on with
      | add s t hs ht => rw [TensorProduct.tmul_add, map_add]; exact add_mem hs ht
      | smul_tprod r a =>
        rw [TensorProduct.tmul_smul, map_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, y, v, a 0, ?_⟩)
        exact congrArg (coeff k M ![x, y] v) (funext fun i => by fin_cases i; rfl)

/-- The chains of degree two are sums of the `u ⊗ g ⊗ f`. -/
theorem span_chain₂ : Submodule.span k {z | ∃ (x y w : C) (u : (M.obj x).obj (op y)) (g : w ⟶ y)
    (f : x ⟶ w), chain₂ k M u g f = z} = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z => ?_
  induction z using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add u v hu hv => exact add_mem hu hv
  | of c z =>
    obtain ⟨x, y, w, rfl⟩ : ∃ x y w, c = ![x, y, w] :=
      ⟨c 0, c 1, c 2, funext fun i => by fin_cases i <;> rfl⟩
    rw [← DirectSum.lof_eq_of k]
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
    | tmul v t =>
      induction t using PiTensorProduct.induction_on with
      | add s t hs ht => rw [TensorProduct.tmul_add, map_add]; exact add_mem hs ht
      | smul_tprod r a =>
        rw [TensorProduct.tmul_smul, map_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, y, w, v, a 0, a 1, ?_⟩)
        exact congrArg (coeff k M ![x, y, w] v) (funext fun i => by fin_cases i <;> rfl)

/-- The chain `u` of degree zero, as a linear map in `u`. -/
def loopChain (x : C) : (M.obj x).obj (op x) →ₗ[k] CoeffChains k M 0 where
  toFun u := chain₀ k M u
  map_add' u v := by
    unfold chain₀ coeff
    rw [← map_add]
    exact congrArg _ (TensorProduct.add_tmul u v _)
  map_smul' r u := by
    unfold chain₀ coeff
    rw [← map_smul]
    rfl

/-- The element of `M(x, x)` of a chain of degree zero. -/
def toDiagonal : CoeffChains k M 0 →ₗ[k] ⨁ x : C, ((M.obj x).obj (op x)) :=
  DirectSum.toModule k _ _ fun c =>
    DirectSum.lof k C (fun x => ((M.obj x).obj (op x))) (c 0) ∘ₗ
      (TensorProduct.rid k _).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap

/-- The element of `M(x, x)` of the chain `u` is `u`. -/
theorem toDiagonal_chain₀ (x : C) (u : (M.obj x).obj (op x)) :
    toDiagonal k M (chain₀ k M u) = DirectSum.lof k C (fun x => ((M.obj x).obj (op x))) x u := by
  refine (DirectSum.toModule_lof k _ _).trans (congrArg (DirectSum.lof k C _ x) ?_)
  refine (congrArg (TensorProduct.rid k _) (TensorProduct.map_tmul _ _ _ _)).trans ?_
  refine (TensorProduct.rid_tmul _ _).trans ?_
  refine (congrArg (fun r : k => r • u) (PiTensorProduct.isEmptyEquiv_apply_tprod _ _)).trans ?_
  exact one_smul k u

/-- The chain of degree zero of a sum of elements of the `M(x, x)`. -/
def ofDiagonal : (⨁ x : C, ((M.obj x).obj (op x))) →ₗ[k] CoeffChains k M 0 :=
  DirectSum.toModule k C _ (loopChain k M)

/-- The chain of the element `u` of `M(x, x)`. -/
theorem ofDiagonal_lof (x : C) (u : (M.obj x).obj (op x)) :
    ofDiagonal k M (DirectSum.lof k C (fun x => ((M.obj x).obj (op x))) x u) = chain₀ k M u := by
  rw [ofDiagonal, DirectSum.toModule_lof]
  rfl

/-- The chains of degree zero are the sums of elements of the `M(x, x)`. -/
def diagonalEquiv : CoeffChains k M 0 ≃ₗ[k] ⨁ x : C, ((M.obj x).obj (op x)) :=
  LinearEquiv.ofLinearMap (toDiagonal k M) (ofDiagonal k M)
    (DirectSum.linearMap_ext k fun x => LinearMap.ext fun u => by
      show toDiagonal k M (ofDiagonal k M (DirectSum.lof k C _ x u)) = DirectSum.lof k C _ x u
      rw [ofDiagonal_lof, toDiagonal_chain₀])
    (DirectSum.linearMap_ext k fun c => TensorProduct.ext' fun v t => by
      obtain ⟨x, rfl⟩ : ∃ x, c = ![x] := ⟨c 0, funext fun i => by fin_cases i; rfl⟩
      induction t using PiTensorProduct.induction_on with
      | smul_tprod r a =>
        rw [TensorProduct.tmul_smul, map_smul, map_smul]
        obtain rfl : a = finZeroElim := funext fun i => i.elim0
        congr 1
        exact (congrArg (ofDiagonal k M) (toDiagonal_chain₀ k M x v)).trans
          (ofDiagonal_lof k M x v)
      | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht])

/-- The equivalence takes the chain `u` to `u`, at the object `x`. -/
theorem diagonalEquiv_chain₀ (x : C) (u : (M.obj x).obj (op x)) :
    diagonalEquiv k M (chain₀ k M u) = DirectSum.lof k C (fun x => ((M.obj x).obj (op x))) x u :=
  toDiagonal_chain₀ k M x u

variable [Linear.IsBimodule k M]

/-- The image of the first differential is spanned by the `u f - f u`. -/
theorem range_coeffDifferential_diagonal :
    (LinearMap.range (coeffDifferential k M 0)).map (diagonalEquiv k M).toLinearMap =
      Submodule.span k {w | ∃ (x y : C) (u : (M.obj x).obj (op y)) (f : x ⟶ y),
        w = DirectSum.lof k C (fun x => ((M.obj x).obj (op x))) x ((M.obj x).map f.op u) -
          DirectSum.lof k C (fun x => ((M.obj x).obj (op x))) y ((M.map f).app (op y) u)} := by
  have key : ∀ (x y : C) (u : (M.obj x).obj (op y)) (f : x ⟶ y),
      diagonalEquiv k M (coeffDifferential k M 0 (chain₁ k M u f)) =
        DirectSum.lof k C (fun x => ((M.obj x).obj (op x))) x ((M.obj x).map f.op u) -
          DirectSum.lof k C (fun x => ((M.obj x).obj (op x))) y ((M.map f).app (op y) u) :=
    fun x y u f => by
      rw [coeffDifferential_one, map_sub]
      exact congrArg₂ (· - ·) (diagonalEquiv_chain₀ k M x _) (diagonalEquiv_chain₀ k M y _)
  rw [LinearMap.range_eq_map, ← span_chain₁ k M, Submodule.map_span, Submodule.map_span]
  refine congrArg (Submodule.span k) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨_, ⟨x, y, u, f, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, y, u, f, key x y u f⟩
  · rintro ⟨x, y, u, f, rfl⟩
    exact ⟨_, ⟨_, ⟨x, y, u, f, rfl⟩, rfl⟩, key x y u f⟩

/-- **Coinvariants**: the homology of degree zero with coefficients in `M` is the sum of the
`M(x, x)` modulo the `u f - f u`, for `u ∈ M(y, x)` and `f : x ⟶ y`. -/
theorem nonempty_homology_zero_bimodule :
    Nonempty ((Linear.hochschildComplexWith k M).homology 0 ≃ₗ[k]
      (⨁ x : C, ((M.obj x).obj (op x))) ⧸
        Submodule.span k {w | ∃ (x y : C) (u : (M.obj x).obj (op y)) (f : x ⟶ y),
          w = DirectSum.lof k C (fun x => ((M.obj x).obj (op x))) x ((M.obj x).map f.op u) -
            DirectSum.lof k C (fun x => ((M.obj x).obj (op x))) y ((M.map f).app (op y) u)}) := by
  let K := Linear.hochschildComplexWith k M
  have e := (K.isoHomologyι₀).toLinearEquiv
  have h2 := (IsColimit.coconePointUniqueUpToIso (K.opcyclesIsCokernel 1 0 (by simp))
    (ModuleCat.cokernelIsColimit (K.d 1 0))).toLinearEquiv
  refine ⟨e ≪≫ₗ h2 ≪≫ₗ Submodule.Quotient.equiv _ _ (diagonalEquiv k M) ?_⟩
  rw [← range_coeffDifferential_diagonal k M, hochschildComplex_d]
  rfl

variable (C) in
/-- **Several objects**: the homology of degree zero is the sum of the endomorphisms of the
objects modulo the `f ≫ g - g ≫ f`. -/
theorem nonempty_homology_zero_objects :
    Nonempty ((Linear.hochschildComplex k C).homology 0 ≃ₗ[k]
      (⨁ x : C, (x ⟶ x)) ⧸ Submodule.span k {w | ∃ (x y : C) (f : x ⟶ y) (g : y ⟶ x),
        w = DirectSum.lof k C (fun x => (x ⟶ x)) x (f ≫ g) -
          DirectSum.lof k C (fun x => (x ⟶ x)) y (g ≫ f)}) := by
  obtain ⟨e⟩ := nonempty_homology_zero_bimodule k (linearYoneda k C)
  refine ⟨e.trans (Submodule.quotEquivOfEq _ _ (congrArg (Submodule.span k) ?_))⟩
  ext w
  exact ⟨fun ⟨x, y, u, f, h⟩ => ⟨x, y, f, u, h⟩, fun ⟨x, y, f, g, h⟩ => ⟨x, y, g, f, h⟩⟩

variable (C) in
/-- **Normalisation**: the chains with an identity among the entries after the first can be
divided out without changing the homology. -/
theorem exists_normalized : ∃ (N : ChainComplex (ModuleCat.{0} k) ℕ)
    (π : Linear.hochschildComplex k C ⟶ N), QuasiIso π ∧ ∀ m, Function.Surjective (π.f m).hom ∧
      ∀ z : CoeffChains k (linearYoneda k C) m, (π.f m).hom z = 0 ↔
        z ∈ Submodule.span k {w | ∃ (c : Fin (m + 1) → C)
          (x : ((linearYoneda k C).obj (c 0)).obj (op (c (0 + 1))))
          (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ),
          (∃ (i : Fin m) (e : c (i.succ + 1) = c i.succ), a i = eqToHom e) ∧
            coeff k (linearYoneda k C) c x a = w} :=
  Checks.HochschildNormalized.exists_normalized k C

end SeveralObjects

/-- The category with one object and the algebra `A` as endomorphisms. -/
structure Endo (A : Type) : Type where

variable (k : Type) [CommRing k] (A : Type) [Ring A] [Algebra k A]

instance : Category (Endo A) where
  Hom _ _ := A
  id _ := (1 : A)
  comp f g := (g * f : A)
  id_comp f := mul_one f
  comp_id f := one_mul f
  assoc f g h := (mul_assoc h g f).symm

instance (X Y : Endo A) : AddCommGroup (X ⟶ Y) := inferInstanceAs (AddCommGroup A)

instance : Preadditive (Endo A) where
  homGroup _ _ := inferInstance
  add_comp _ _ _ f g h := mul_add h f g
  comp_add _ _ _ f g h := add_mul g h f

instance (X Y : Endo A) : Module k (X ⟶ Y) := inferInstanceAs (Module k A)

instance : Linear k (Endo A) where
  homModule _ _ := inferInstance
  smul_comp _ _ _ r f g := mul_smul_comm r g f
  comp_smul _ _ _ f r g := smul_mul_assoc r g f

variable {A}

/-- The only tuple of objects. -/
abbrev star (n : ℕ) : Fin n → Endo A := fun _ => ⟨⟩

/-- The chain of a list of elements. -/
abbrev chain {m : ℕ} (a : Fin (m + 1) → A) : Hochschild.Chains k (Endo A) m :=
  of k (star (m + 1)) a

variable {m : ℕ}

/-- An inner face multiplies two neighbouring entries, in their order. -/
theorem innerFace_chain (i : Fin (m + 1)) (a : Fin (m + 2) → A) :
    innerFace k (Endo A) i (chain k a) =
      chain k fun j => if j = i then a i.castSucc * a i.succ else a (i.succ.succAbove j) := by
  simp [chain, of, innerFace]
  congr 2
  funext j
  unfold innerEntry
  split_ifs with h
  · subst h
    simp
    rfl
  · simp

/-- Rotating moves the last entry to the front. -/
theorem rotate_chain (a : Fin (m + 1) → A) :
    rotate k (Endo A) (chain k a) = chain k fun j => a (j - 1) := by
  simp [chain, of, rotate]

/-- The differential of degree one is `a ⊗ b ↦ a b - b a`. -/
theorem differential_one (a b : A) :
    differential k (Endo A) 0 (chain k ![a, b]) = chain k ![a * b] - chain k ![b * a] := by
  have h₀ : face k (Endo A) 0 (chain k ![a, b]) = chain k ![a * b] := by
    show face k (Endo A) (Fin.castSucc 0) _ = _
    rw [face, Fin.lastCases_castSucc, innerFace_chain]
    congr 1; funext j; fin_cases j; rfl
  have h₁ : face k (Endo A) 1 (chain k ![a, b]) = chain k ![b * a] := by
    show face k (Endo A) (Fin.last 1) _ = _
    rw [face, Fin.lastCases_last, LinearMap.comp_apply, rotate_chain, innerFace_chain]
    congr 1; funext j; fin_cases j; rfl
  simp [differential, Fin.sum_univ_two, h₀, h₁, sub_eq_add_neg]

/-- The differential of degree two is `a ⊗ b ⊗ c ↦ a b ⊗ c - a ⊗ b c + c a ⊗ b`. -/
theorem differential_two (a b c : A) :
    differential k (Endo A) 1 (chain k ![a, b, c]) =
      chain k ![a * b, c] - chain k ![a, b * c] + chain k ![c * a, b] := by
  have h₀ : face k (Endo A) 0 (chain k ![a, b, c]) = chain k ![a * b, c] := by
    show face k (Endo A) (Fin.castSucc 0) _ = _
    rw [face, Fin.lastCases_castSucc, innerFace_chain]
    congr 1; funext j; fin_cases j <;> rfl
  have h₁ : face k (Endo A) 1 (chain k ![a, b, c]) = chain k ![a, b * c] := by
    show face k (Endo A) (Fin.castSucc 1) _ = _
    rw [face, Fin.lastCases_castSucc, innerFace_chain]
    congr 1; funext j; fin_cases j <;> rfl
  have h₂ : face k (Endo A) 2 (chain k ![a, b, c]) = chain k ![c * a, b] := by
    show face k (Endo A) (Fin.last 2) _ = _
    rw [face, Fin.lastCases_last, LinearMap.comp_apply, rotate_chain, innerFace_chain]
    congr 1; funext j; fin_cases j <;> rfl
  simp [differential, Fin.sum_univ_three, h₀, h₁, h₂, sub_eq_add_neg]

/-- The differential of degree `m + 1` is the alternating sum of the products of neighbours, the last
of which is that of the last entry and the first. -/
theorem differential_chain (a : Fin (m + 2) → A) :
    differential k (Endo A) m (chain k a) =
      ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) •
          chain k (fun j => if j = i then a i.castSucc * a i.succ else a (i.succ.succAbove j)) +
        (-1 : k) ^ (m + 1) •
          chain k fun j => if j = 0 then a (Fin.last _) * a 0 else a j.castSucc := by
  rw [differential, LinearMap.sum_apply, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, face, Fin.lastCases_castSucc, innerFace_chain]
    rfl
  · rw [LinearMap.smul_apply, face, Fin.lastCases_last, LinearMap.comp_apply, rotate_chain,
      innerFace_chain]
    congr 2
    funext j
    have e : (0 : Fin (m + 2)) - 1 = Fin.last _ := Fin.ext (by simp)
    split_ifs with h
    · rw [Fin.castSucc_zero, e, Fin.succ_zero_eq_one, sub_self]
    · refine congrArg a (Fin.ext ?_)
      have := Fin.val_ne_of_ne h
      simp only [Fin.coe_sub_one, val_succAbove_succ, Fin.ext_iff]
      grind

variable (A m) in
/-- Multiplying the entries of a chain out, in their order. -/
def product : Hochschild.Chains k (Endo A) m →ₗ[k] A :=
  DirectSum.toModule k _ _ fun _ => PiTensorProduct.lift
    (show MultilinearMap k (fun _ : Fin (m + 1) => A) A from
      MultilinearMap.mkPiAlgebraFin k (m + 1) A)

theorem product_chain (a : Fin (m + 1) → A) :
    product k A m (chain k a) = (List.ofFn a).prod := by
  simp [product, chain, of]

/-- Multiplied out, the differential of degree two is `a ⊗ b ⊗ c ↦ c a b`. -/
theorem product_differential_two (a b c : A) :
    product k A 1 (differential k (Endo A) 1 (chain k ![a, b, c])) = c * a * b := by
  rw [differential_two, map_add, map_sub, product_chain, product_chain, product_chain]
  simp [mul_assoc]

/-- Over a commutative algebra the differential vanishes in degree one. -/
theorem differential_one_comm {R : Type} [CommRing R] [Algebra k R] (a b : R) :
    differential k (Endo R) 0 (chain k ![a, b]) = 0 := by
  rw [differential_one, mul_comm a b, sub_self]

/-- Over the `2 × 2` matrices it does not. -/
theorem differential_one_ne_zero :
    differential ℚ (Endo (Matrix (Fin 2) (Fin 2) ℚ)) 0
      (chain ℚ ![!![0, 1; 0, 0], !![0, 0; 1, 0]]) ≠ 0 := fun h => by
  have := congrArg (fun x => product ℚ (Matrix (Fin 2) (Fin 2) ℚ) 0 x 0 0) h
  rw [differential_one] at this
  simp [product_chain] at this

/-- The only object. -/
abbrev pt : Endo A := ⟨⟩

variable {k}

/-- The first differential of the complex of an algebra is `a ⊗ b ↦ a b - b a`. -/
theorem hochschildComplex_d_one (a b : A) :
    ((Linear.hochschildComplex k (Endo A)).d 1 0).hom
        (chain₁ k (linearYoneda k (Endo A)) (x := pt) (y := pt) a b) =
      (chain₀ k (linearYoneda k (Endo A)) (x := pt) (a * b : A) -
        chain₀ k (linearYoneda k (Endo A)) (x := pt) (b * a : A) :
          CoeffChains k (linearYoneda k (Endo A)) 0) := by
  unfold Linear.hochschildComplex
  rw [hochschildComplex_d]
  exact coeffDifferential_one k (linearYoneda k (Endo A)) (x := pt) (y := pt) a b

/-- The second is `a ⊗ b ⊗ c ↦ a b ⊗ c - a ⊗ b c + c a ⊗ b`. -/
theorem hochschildComplex_d_two (a b c : A) :
    ((Linear.hochschildComplex k (Endo A)).d 2 1).hom
        (chain₂ k (linearYoneda k (Endo A)) (x := pt) (y := pt) (z := pt) a b c) =
      (chain₁ k (linearYoneda k (Endo A)) (x := pt) (y := pt) (a * b : A) c -
          chain₁ k (linearYoneda k (Endo A)) (x := pt) (y := pt) a (b * c : A) +
        chain₁ k (linearYoneda k (Endo A)) (x := pt) (y := pt) (c * a : A) b :
          CoeffChains k (linearYoneda k (Endo A)) 1) := by
  unfold Linear.hochschildComplex
  rw [hochschildComplex_d]
  exact coeffDifferential_two k (linearYoneda k (Endo A)) (x := pt) (y := pt) (z := pt) a b c

/-- **All degrees**: on the chains of an algebra the differential of the complex is the alternating
sum of the products of neighbours, with the sign `(-1) ^ (m + 1)` at the product of the last entry
and the first. -/
theorem hochschildComplex_d_chain (a : Fin (m + 2) → A) :
    ((Linear.hochschildComplex k (Endo A)).d (m + 1) m).hom (selfCoeff k (m + 1) (chain k a)) =
      selfCoeff k m (∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) •
          chain k (fun j => if j = i then a i.castSucc * a i.succ else a (i.succ.succAbove j)) +
        (-1 : k) ^ (m + 1) •
          chain k fun j => if j = 0 then a (Fin.last _) * a 0 else a j.castSucc) := by
  unfold Linear.hochschildComplex
  rw [hochschildComplex_d, ← differential_chain]
  exact coeffDifferential_selfCoeff k _

/-- A complex with no boundary in degree one has no cyclic differential there. -/
theorem differential_eq_zero_of_d_eq_zero {C : Type} [Category.{0} C] [Preadditive C] [Linear k C]
    (h : (Linear.hochschildComplex k C).d 1 0 = 0) (x : Chains k C 1) :
    differential k C 0 x = 0 := by
  unfold Linear.hochschildComplex at h
  rw [hochschildComplex_d] at h
  have h' : coeffDifferential k (linearYoneda k C) 0 = 0 := congrArg ModuleCat.Hom.hom h
  refine (selfCoeff_bijective (C := C) k).1 ?_
  rw [← coeffDifferential_selfCoeff, h', LinearMap.zero_apply, map_zero]

/-- Some linear category has a boundary in degree one: that of the `2 × 2` matrices. -/
theorem hochschildComplex_d_one_ne_zero :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℚ C),
      (Linear.hochschildComplex ℚ C).d 1 0 ≠ 0 :=
  ⟨Endo (Matrix (Fin 2) (Fin 2) ℚ), inferInstance, inferInstance, inferInstance,
    fun h => differential_one_ne_zero (differential_eq_zero_of_d_eq_zero h _)⟩

/-- **Degenerate chains**: `a ⊗ 1` is the boundary of `a ⊗ 1 ⊗ 1`. -/
theorem hochschildComplex_d_two_degenerate (a : A) :
    ((Linear.hochschildComplex k (Endo A)).d 2 1).hom
        (chain₂ k (linearYoneda k (Endo A)) (x := pt) (y := pt) (z := pt) a (1 : A) (1 : A)) =
      (chain₁ k (linearYoneda k (Endo A)) (x := pt) (y := pt) a (1 : A) :
        CoeffChains k (linearYoneda k (Endo A)) 1) := by
  rw [hochschildComplex_d_two]
  simp only [mul_one, one_mul, sub_self, zero_add]
  rfl

section Bimodule

open Opposite

variable (M : Endo A ⥤ (Endo A)ᵒᵖ ⥤ ModuleCat.{0} k) [Linear.IsBimodule k M]

variable (k A) in
/-- The chains of degree zero with coefficients are the bimodule. -/
def degreeZero : CoeffChains k M 0 ≃ₗ[k] (M.obj (pt (A := A))).obj (op pt) :=
  LinearEquiv.ofLinearMap
    (DirectSum.toModule k _ _ fun _ =>
      (TensorProduct.rid k _).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap)
    { toFun := fun v => chain₀ k M v
      map_add' := fun v w => by simp [chain₀, coeff, TensorProduct.add_tmul]
      map_smul' := fun r v => by simp [chain₀, coeff, ← TensorProduct.smul_tmul'] }
    (LinearMap.ext fun v => by simp [chain₀, coeff])
    (DirectSum.linearMap_ext k fun c => TensorProduct.ext' fun v t => by
      obtain rfl : c = ![pt] := funext fun _ => rfl
      induction t using PiTensorProduct.induction_on with
      | smul_tprod r a =>
        rw [TensorProduct.tmul_smul, map_smul, map_smul]
        obtain rfl : a = finZeroElim := funext fun i => i.elim0
        congr 1
        simp [chain₀, coeff]
      | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht])

/-- The image of the first differential is spanned by the elements `v a - a v`. -/
theorem range_coeffDifferential :
    (LinearMap.range (coeffDifferential k M 0)).map (degreeZero k A M).toLinearMap =
      Submodule.span k {w | ∃ (v : (M.obj (pt (A := A))).obj (op pt)) (a : A),
        w = (M.obj pt).map (Quiver.Hom.op (X := pt) (Y := pt) a) v -
          (M.map (X := pt) (Y := pt) a).app (op pt) v} := by
  have hz : ∀ w, degreeZero k A M (chain₀ k M (x := pt) w) = w := fun w => by
    simp [degreeZero, chain₀, coeff]
  have key : ∀ v (a : A), degreeZero k A M (coeffDifferential k M 0
      (chain₁ k M (x := pt) (y := pt) v a)) =
        (M.obj pt).map (Quiver.Hom.op (X := pt) (Y := pt) a) v -
          (M.map (X := pt) (Y := pt) a).app (op pt) v := fun v a => by
    rw [coeffDifferential_one, map_sub]
    exact congrArg₂ (· - ·) (hz _) (hz _)
  apply le_antisymm
  · rw [← LinearMap.range_comp]
    rintro _ ⟨z, rfl⟩
    induction z using DirectSum.induction_on with
    | zero => simp
    | of c z =>
      obtain rfl : c = ![pt, pt] := funext fun _ => rfl
      rw [← DirectSum.lof_eq_of k]
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul v t =>
        induction t using PiTensorProduct.induction_on with
        | smul_tprod r a =>
          rw [TensorProduct.tmul_smul, map_smul, map_smul]
          refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, a 0, ?_⟩)
          rw [← key]
          refine congrArg (fun z => degreeZero k A M (coeffDifferential k M 0 z)) ?_
          show coeff k M ![pt, pt] v a = _
          rw [chain₁, show a = Fin.cons (a 0) finZeroElim from
            funext fun i => by fin_cases i; rfl]
          rfl
        | add s t hs ht => rw [TensorProduct.tmul_add, map_add, map_add]; exact add_mem hs ht
      | add s t hs ht => rw [map_add, map_add]; exact add_mem hs ht
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
  · rw [Submodule.span_le]
    rintro _ ⟨v, a, rfl⟩
    exact ⟨_, ⟨chain₁ k M (x := pt) (y := pt) v a, rfl⟩, key v a⟩

/-- The homology of degree zero with coefficients in a bimodule is its coinvariants, the
bimodule modulo the span of the `v a - a v`. -/
theorem nonempty_homology_zero_coinvariants :
    Nonempty ((Linear.hochschildComplexWith k M).homology 0 ≃ₗ[k]
      (M.obj (pt (A := A))).obj (op pt) ⧸
        Submodule.span k {w | ∃ (v : (M.obj (pt (A := A))).obj (op pt)) (a : A),
          w = (M.obj pt).map (Quiver.Hom.op (X := pt) (Y := pt) a) v -
            (M.map (X := pt) (Y := pt) a).app (op pt) v}) := by
  let K := Linear.hochschildComplexWith k M
  have e := (K.isoHomologyι₀).toLinearEquiv
  have h2 := (IsColimit.coconePointUniqueUpToIso (K.opcyclesIsCokernel 1 0 (by simp))
    (ModuleCat.cokernelIsColimit (K.d 1 0))).toLinearEquiv
  refine ⟨e ≪≫ₗ h2 ≪≫ₗ Submodule.Quotient.equiv _ _ (degreeZero k A M) ?_⟩
  rw [← range_coeffDifferential M, hochschildComplex_d]
  rfl

end Bimodule

/-- The homology of degree zero is the algebra modulo the span of its commutators. -/
theorem nonempty_homology_zero :
    Nonempty ((Linear.hochschildComplex k (Endo A)).homology 0 ≃ₗ[k]
      A ⧸ Submodule.span k {x : A | ∃ a b : A, x = a * b - b * a}) :=
  nonempty_homology_zero_coinvariants (linearYoneda k (Endo A))

/-- The commutators of the `2 × 2` matrices span the kernel of the trace. -/
theorem matrix_commutators_eq_ker_trace :
    Submodule.span ℚ {x : Matrix (Fin 2) (Fin 2) ℚ | ∃ a b, x = a * b - b * a} =
      LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℚ ℚ) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    simp [Matrix.trace_mul_comm a b]
  · intro x hx
    have h11 : x 1 1 = - x 0 0 := by
      simp [Matrix.trace, Fin.sum_univ_two] at hx; exact eq_neg_of_add_eq_zero_right hx
    have hx' : x = x 0 1 • (!![1, 0; 0, 0] * !![0, 1; 0, 0] - !![0, 1; 0, 0] * !![1, 0; 0, 0]) +
        x 1 0 • (!![0, 0; 0, 1] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 0; 0, 1]) +
        x 0 0 • (!![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h11]
    rw [hx']
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩))

/-- The homology of degree zero of the `2 × 2` matrices is the field, by the trace. -/
theorem nonempty_homology_zero_matrix :
    Nonempty
      ((Linear.hochschildComplex ℚ (Endo (Matrix (Fin 2) (Fin 2) ℚ))).homology 0 ≃ₗ[ℚ] ℚ) := by
  obtain ⟨e⟩ := nonempty_homology_zero (k := ℚ) (A := Matrix (Fin 2) (Fin 2) ℚ)
  refine ⟨e ≪≫ₗ Submodule.quotEquivOfEq _ _ matrix_commutators_eq_ker_trace ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ fun r => ⟨!![r, 0; 0, 0], by simp [Matrix.trace]⟩⟩

/-- That of a commutative algebra is the algebra. -/
theorem nonempty_homology_zero_comm {R : Type} [CommRing R] [Algebra k R] :
    Nonempty ((Linear.hochschildComplex k (Endo R)).homology 0 ≃ₗ[k] R) := by
  obtain ⟨e⟩ := nonempty_homology_zero (k := k) (A := R)
  refine ⟨e ≪≫ₗ Submodule.quotEquivOfEqBot _ (Submodule.span_eq_bot.2 ?_)⟩
  rintro _ ⟨a, b, rfl⟩
  rw [mul_comm, sub_self]

/-- Over the ground ring each degree has one generator. -/
theorem product_injective (m : ℕ) : Function.Injective (product k k m) := by
  let s : k →ₗ[k] Chains k (Endo k) m := LinearMap.toSpanSingleton k _ (chain k fun _ => (1 : k))
  have hs : s ∘ₗ product k k m = LinearMap.id := by
    refine DirectSum.linearMap_ext k fun c => PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
    obtain rfl : c = star (m + 1) := funext fun i => rfl
    show s (product k k m (chain k a)) = chain k a
    have h := (of k (star (A := k) (m + 1))).map_smul_univ (fun i => (a i : k)) (fun _ => (1 : k))
    rw [product_chain, List.prod_ofFn]
    simp only [smul_eq_mul, mul_one] at h
    exact h.symm
  exact Function.LeftInverse.injective (g := s) fun x => LinearMap.congr_fun hs x

/-- Over the ground ring the differential onto degree one is surjective. -/
theorem coeffDifferential_one_surjective :
    Function.Surjective (coeffDifferential k (linearYoneda k (Endo k)) 1) := fun x => by
  obtain ⟨y, rfl⟩ := (selfCoeff_bijective k (C := Endo k) (m := 1)).2 x
  refine ⟨selfCoeff k 2 (product k k 1 y • chain k ![(1 : k), 1, 1]), ?_⟩
  rw [coeffDifferential_selfCoeff]
  refine congrArg (selfCoeff k 1) (product_injective 1 ?_)
  rw [map_smul, map_smul, product_differential_two]
  simp

/-- The ground ring has no homology in degree one. -/
theorem isZero_homology_one_self :
    IsZero ((Linear.hochschildComplex k (Endo k)).homology 1) := by
  refine ((Linear.hochschildComplex k (Endo k)).exactAt_iff_isZero_homology 1).1
    ((HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)).2
      ((ShortComplex.moduleCat_exact_iff _).2 fun x _ => ?_))
  obtain ⟨w, hw⟩ := coeffDifferential_one_surjective (k := k) x
  refine ⟨w, ?_⟩
  rw [HomologicalComplex.shortComplexFunctor'_obj_f]
  unfold Linear.hochschildComplex
  rw [hochschildComplex_d]
  exact hw

/-- The homology of the ground ring vanishes in positive degrees. -/
theorem isZero_homology_self {m : ℕ} (hm : m ≠ 0) :
    IsZero ((Linear.hochschildComplex k (Endo k)).homology m) := by
  obtain ⟨N, π, hπ, h⟩ := exists_normalized k (Endo k)
  have hz : ∀ z : CoeffChains k (linearYoneda k (Endo k)) m, (π.f m).hom z = 0 := fun z => by
    refine ((h m).2 z).2 ?_
    induction z using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add z z' hz hz' => exact add_mem hz hz'
    | of c z =>
      rw [← DirectSum.lof_eq_of k]
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | add z z' hz hz' => rw [map_add]; exact add_mem hz hz'
      | tmul x t =>
        induction t using PiTensorProduct.induction_on with
        | add s t hs ht => rw [TensorProduct.tmul_add, map_add]; exact add_mem hs ht
        | smul_tprod r a =>
          rw [TensorProduct.tmul_smul, map_smul]
          let i : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
          have ha : coeff k (linearYoneda k (Endo k)) c x a =
              (show k from a i) • coeff k (linearYoneda k (Endo k)) c x
                (Function.update a i (1 : k)) := by
            have hu : PiTensorProduct.tprod k a =
                (show k from a i) • PiTensorProduct.tprod k (Function.update a i (1 : k)) := by
              rw [← MultilinearMap.map_update_smul]
              congr 1
              rw [show ((show k from a i) • (1 : k) : k) = a i from mul_one _]
              exact (Function.update_eq_self i a).symm
            rw [coeff, hu, TensorProduct.tmul_smul, map_smul]
            rfl
          refine Submodule.smul_mem _ r ?_
          show coeff k (linearYoneda k (Endo k)) c x a ∈ _
          rw [ha]
          exact Submodule.smul_mem _ _ <| Submodule.subset_span
            ⟨c, x, Function.update a i (1 : k), ⟨i, rfl, Function.update_self i _ a⟩, rfl⟩
  have hN : IsZero (N.X m) := by
    refine ModuleCat.isZero_of_iff_subsingleton.2 ⟨fun w w' => ?_⟩
    obtain ⟨z, rfl⟩ := (h m).1 w
    obtain ⟨z', rfl⟩ := (h m).1 w'
    exact (hz z).trans (hz z').symm
  have hH : IsZero (N.homology m) :=
    ((N.exactAt_iff m).2 (ShortComplex.exact_of_isZero_X₂ _ hN)).isZero_homology
  exact hH.of_iso (isoOfQuasiIsoAt π m)

section Kaehler

open Opposite DirectSum TensorProduct

variable (k) (R : Type) [CommRing R] [Algebra k R]

/-- The relation that makes `b ↦ 1 ⊗ b` a derivation. -/
def leibnizRelation (b c : R) : R ⊗[k] R := b ⊗ₜ c - 1 ⊗ₜ (b * c) + c ⊗ₜ b

/-- The map `b ↦ 1 ⊗ b` modulo the relations. -/
def classDerivation : Derivation k R
    ((R ⊗[k] R) ⧸ Submodule.span R (Set.range fun p : R × R => leibnizRelation k R p.1 p.2)) :=
  Derivation.mk' ((Submodule.mkQ _).restrictScalars k ∘ₗ TensorProduct.mk k R R 1) fun b c => by
    show Submodule.Quotient.mk _ = b • Submodule.Quotient.mk _ + c • Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
      eq_comm, Submodule.Quotient.eq]
    refine Submodule.subset_span ⟨(b, c), ?_⟩
    simp only [leibnizRelation, TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
    abel

/-- The tensors `a ⊗ b` with `a D b = 0` are spanned by the relations. -/
theorem ker_tensorProductTo : LinearMap.ker (KaehlerDifferential.D k R).tensorProductTo =
    Submodule.span R (Set.range fun p : R × R => leibnizRelation k R p.1 p.2) := by
  apply le_antisymm
  · have h : (classDerivation k R).liftKaehlerDifferential ∘ₗ
        (KaehlerDifferential.D k R).tensorProductTo = Submodule.mkQ _ :=
      TensorProduct.AlgebraTensorModule.ext fun a b => by
        rw [LinearMap.comp_apply, Derivation.tensorProductTo_tmul, map_smul,
          Derivation.liftKaehlerDifferential_comp_D]
        show a • Submodule.Quotient.mk (1 ⊗ₜ b) = Submodule.Quotient.mk (a ⊗ₜ b)
        rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    intro z hz
    rw [← Submodule.ker_mkQ (Submodule.span R _), ← h, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearMap.mem_ker.1 hz, map_zero]
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨b, c⟩, rfl⟩
    simp [leibnizRelation, Derivation.tensorProductTo_tmul]

/-- The chains of one cyclic tuple are the tensors `a ⊗ b`. -/
def entriesEquiv (c : Fin 2 → Endo R) :
    ((linearYoneda k (Endo R)).obj (c 0)).obj (op (c (0 + 1))) ⊗[k]
      (⨂[k] i : Fin 1, (c (i.succ + 1) ⟶ c i.succ)) ≃ₗ[k] R ⊗[k] R :=
  (TensorProduct.congr (LinearEquiv.refl k R) (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) :
    R ⊗[k] (⨂[k] _ : Fin 1, R) ≃ₗ[k] R ⊗[k] R)

/-- The tensor `a ⊗ b` of a chain of degree one. -/
def pairTensor : CoeffChains k (linearYoneda k (Endo R)) 1 →ₗ[k] R ⊗[k] R :=
  DirectSum.toModule k _ _ fun c => (entriesEquiv k R c).toLinearMap

/-- The chain `a ⊗ b` is the tensor `a ⊗ b`. -/
theorem pairTensor_chain₁ (a b : R) :
    pairTensor k R (chain₁ k (linearYoneda k (Endo R)) (x := pt) (y := pt) a b) = a ⊗ₜ b := by
  refine (DirectSum.toModule_lof k _ _).trans ?_
  refine (TensorProduct.congr_tmul _ _ _ _).trans (congrArg (a ⊗ₜ[k] ·) ?_)
  exact PiTensorProduct.subsingletonEquiv_apply_tprod _ _

/-- Over an algebra a chain of degree one is determined by its tensor. -/
theorem pairTensor_injective : Function.Injective (pairTensor k R) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  let c : Fin 2 → Endo R := ![pt, pt]
  have h : DirectSum.lof k (Fin 2 → Endo R)
      (fun c => ((linearYoneda k (Endo R)).obj (c 0)).obj (op (c (0 + 1))) ⊗[k]
        (⨂[k] i : Fin 1, (c (i.succ + 1) ⟶ c i.succ))) c (z c) = z :=
    DFinsupp.ext fun c' => by
      obtain rfl : c' = c := funext fun _ => rfl
      exact DFinsupp.single_eq_same
  have ht : entriesEquiv k R c (z c) = 0 := by
    rw [← hz, ← h, pairTensor, DirectSum.toModule_lof, h]
    rfl
  rw [← h, (entriesEquiv k R c).map_eq_zero_iff.1 ht, map_zero]

/-- The second differential is a relation. -/
theorem pairTensor_coeffDifferential (a b c : R) :
    pairTensor k R (coeffDifferential k (linearYoneda k (Endo R)) 1
      (chain₂ k (linearYoneda k (Endo R)) (x := pt) (y := pt) (z := pt) a b c)) =
        a • leibnizRelation k R b c := by
  refine (congrArg (pairTensor k R) (coeffDifferential_two k (linearYoneda k (Endo R))
    (x := pt) (y := pt) (z := pt) a b c)).trans ?_
  rw [map_add, map_sub]
  refine (congrArg₂ (· + ·) (congrArg₂ (· - ·) (pairTensor_chain₁ k R (a * b) c)
    (pairTensor_chain₁ k R a (b * c))) (pairTensor_chain₁ k R (c * a) b)).trans ?_
  simp only [leibnizRelation, smul_add, smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    mul_comm c a]

/-- The differential form `a D b` of a chain `a ⊗ b`. -/
def toForms : CoeffChains k (linearYoneda k (Endo R)) 1 →ₗ[k] Ω[R⁄k] :=
  (KaehlerDifferential.D k R).tensorProductTo.restrictScalars k ∘ₗ pairTensor k R

/-- Every differential form comes from a chain. -/
theorem toForms_surjective : Function.Surjective (toForms k R) := fun w => by
  obtain ⟨t, rfl⟩ := KaehlerDifferential.tensorProductTo_surjective k R w
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add s t hs ht =>
    obtain ⟨z, hz⟩ := hs
    obtain ⟨z', hz'⟩ := ht
    exact ⟨z + z', by rw [map_add, hz, hz', map_add]⟩
  | tmul a b => exact ⟨_, congrArg _ (pairTensor_chain₁ k R a b)⟩

/-- The form of a boundary is zero, by the Leibniz rule. -/
theorem toForms_boundary (a b c : R) :
    toForms k R (coeffDifferential k (linearYoneda k (Endo R)) 1
      (chain₂ k (linearYoneda k (Endo R)) (x := pt) (y := pt) (z := pt) a b c)) = 0 := by
  have h : a • leibnizRelation k R b c ∈
      LinearMap.ker (KaehlerDifferential.D k R).tensorProductTo := by
    rw [ker_tensorProductTo]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b, c), rfl⟩)
  exact (congrArg (KaehlerDifferential.D k R).tensorProductTo
    (pairTensor_coeffDifferential k R a b c)).trans (LinearMap.mem_ker.1 h)

/-- The boundaries are the chains without a differential form. -/
theorem range_coeffDifferential_eq_ker_toForms :
    LinearMap.range (coeffDifferential k (linearYoneda k (Endo R)) 1) =
      LinearMap.ker (toForms k R) := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    have hw := Submodule.eq_top_iff'.1 (span_chain₂ k (linearYoneda k (Endo R))) w
    rw [LinearMap.mem_ker]
    induction hw using Submodule.span_induction with
    | zero => rw [map_zero, map_zero]
    | add v w _ _ hv hw => rw [map_add, map_add, hv, hw, add_zero]
    | smul r w _ hw => rw [map_smul, map_smul, hw, smul_zero]
    | mem w hw =>
      obtain ⟨x, y, z, a, b, c, rfl⟩ := hw
      obtain rfl : x = pt := rfl
      obtain rfl : y = pt := rfl
      obtain rfl : z = pt := rfl
      exact toForms_boundary k R a b c
  · intro z hz
    have h : pairTensor k R z ∈ Submodule.span R
        (Set.range fun p : R × R => leibnizRelation k R p.1 p.2) := by
      rw [← ker_tensorProductTo]
      exact hz
    suffices ∀ t ∈ Submodule.span R (Set.range fun p : R × R => leibnizRelation k R p.1 p.2),
        ∃ w, pairTensor k R (coeffDifferential k (linearYoneda k (Endo R)) 1 w) = t by
      obtain ⟨w, hw⟩ := this _ h
      exact ⟨w, pairTensor_injective k R hw⟩
    intro t ht
    induction ht using Submodule.closure_induction with
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | add s t _ _ hs ht =>
      obtain ⟨z, hz⟩ := hs
      obtain ⟨z', hz'⟩ := ht
      exact ⟨z + z', by rw [map_add, map_add, hz, hz']⟩
    | smul_mem a t ht =>
      obtain ⟨⟨b, c⟩, rfl⟩ := ht
      exact ⟨_, pairTensor_coeffDifferential k R a b c⟩

/-- Over a commutative algebra the first differential vanishes. -/
theorem coeffDifferential_zero_comm :
    coeffDifferential k (linearYoneda k (Endo R)) 0 = 0 := by
  refine LinearMap.ext_on (span_chain₁ k (linearYoneda k (Endo R))) ?_
  rintro _ ⟨⟨⟩, ⟨⟩, a, b, rfl⟩
  refine (coeffDifferential_one k (linearYoneda k (Endo R)) (x := pt) (y := pt) a b).trans
    (sub_eq_zero.2 (congrArg (chain₀ k (linearYoneda k (Endo R)) (x := pt)) ?_))
  exact @mul_comm R _ a b

/-- **Degree one**: the homology of degree one of a commutative algebra is its module of Kaehler
differentials. -/
theorem nonempty_homology_one_comm :
    Nonempty ((Linear.hochschildComplex k (Endo R)).homology 1 ≃ₗ[k] Ω[R⁄k]) := by
  let K := Linear.hochschildComplex k (Endo R)
  have hd : K.d 1 0 = 0 := by
    show (Linear.hochschildComplexWith k (linearYoneda k (Endo R))).d 1 0 = 0
    rw [hochschildComplex_d, coeffDifferential_zero_comm]
    rfl
  have e := (K.isoHomologyι 1 0 (by simp) hd).toLinearEquiv
  have h2 := (IsColimit.coconePointUniqueUpToIso (K.opcyclesIsCokernel 2 1 (by simp))
    (ModuleCat.cokernelIsColimit (K.d 2 1))).toLinearEquiv
  let q : K.X 1 →ₗ[k] Ω[R⁄k] := toForms k R
  have h3 : LinearMap.range (K.d 2 1).hom = LinearMap.ker q := by
    refine Eq.trans ?_ (range_coeffDifferential_eq_ker_toForms k R)
    show LinearMap.range ((Linear.hochschildComplexWith k (linearYoneda k (Endo R))).d 2 1).hom = _
    rw [hochschildComplex_d]
    rfl
  exact ⟨e ≪≫ₗ h2 ≪≫ₗ Submodule.quotEquivOfEq _ _ h3 ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective q (toForms_surjective k R)⟩

end Kaehler

/-! ### A twisted bimodule -/

/-- The field as a bimodule over `ℚ × ℚ`, by the first projection on the left and the second on
the right. -/
def twisted : Endo (ℚ × ℚ) ⥤ (Endo (ℚ × ℚ))ᵒᵖ ⥤ ModuleCat.{0} ℚ where
  obj _ :=
    { obj := fun _ => ModuleCat.of ℚ ℚ
      map := fun a => ModuleCat.ofHom (LinearMap.lsmul ℚ ℚ (show ℚ × ℚ from a.unop).2)
      map_id := fun _ => ModuleCat.hom_ext (LinearMap.ext fun v => one_mul v)
      map_comp := fun a b => ModuleCat.hom_ext (LinearMap.ext fun v =>
        show ((show ℚ × ℚ from a.unop) * (show ℚ × ℚ from b.unop)).2 * v = _ * (_ * v) by
          rw [Prod.snd_mul]; ring) }
  map a :=
    { app := fun _ => ModuleCat.ofHom (LinearMap.lsmul ℚ ℚ (show ℚ × ℚ from a).1)
      naturality := fun _ _ b => ModuleCat.hom_ext (LinearMap.ext fun v => mul_left_comm _ _ v) }
  map_id _ := NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun v => one_mul v))
  map_comp a b := NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun v =>
    show ((show ℚ × ℚ from b) * (show ℚ × ℚ from a)).1 * v = _ * (_ * v) by
      rw [Prod.fst_mul]; ring))

instance : Linear.IsBimodule ℚ twisted where
  map_add _ _ := ModuleCat.hom_ext (LinearMap.ext fun (v : ℚ) => add_mul _ _ v)
  map_smul r _ := ModuleCat.hom_ext (LinearMap.ext fun (v : ℚ) => mul_assoc r _ v)
  map_op_add _ _ := ModuleCat.hom_ext (LinearMap.ext fun (v : ℚ) => add_mul _ _ v)
  map_op_smul r _ := ModuleCat.hom_ext (LinearMap.ext fun (v : ℚ) => mul_assoc r _ v)

/-- Its coinvariants vanish, while those of `ℚ × ℚ` itself are `ℚ × ℚ`. -/
theorem subsingleton_homology_zero_twisted :
    Subsingleton ((Linear.hochschildComplexWith ℚ twisted).homology 0) := by
  obtain ⟨e⟩ := nonempty_homology_zero_coinvariants twisted
  have h : ∀ v : ℚ, v ∈ Submodule.span ℚ {w : ℚ | ∃ (u : ℚ) (a : ℚ × ℚ),
      w = a.2 * u - a.1 * u} := fun v => Submodule.subset_span ⟨v, (0, 1), by simp⟩
  have : Subsingleton (ℚ ⧸ Submodule.span ℚ {w : ℚ | ∃ (u : ℚ) (a : ℚ × ℚ),
      w = a.2 * u - a.1 * u}) :=
    Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun v _ => h v)
  exact @Equiv.subsingleton _ _ e.toEquiv this

end CategoryTheory.HochschildComplexSanity

end
