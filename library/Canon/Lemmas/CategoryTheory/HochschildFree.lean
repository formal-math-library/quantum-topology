/-
The Hochschild complex with coefficients in a free bimodule.
-/
import Canon.CategoryTheory.Linear.HochschildComplex
import Mathlib.Algebra.Exact.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Coefficients in a free bimodule

The free bimodule on the pair `(p, q)` of objects sends `(X, Y)` to `C(p, Y) ⊗ C(X, q)`.  Splitting
the first factor, `(u ⊗ v) ⊗ a₁ ⊗ ⋯ ↦ (u ⊗ 1) ⊗ v ⊗ a₁ ⊗ ⋯`, is an extra degeneracy, so the
complex is acyclic in positive degrees.

## Main results

* `CategoryTheory.Hochschild.free_homotopy`: the contraction.
* `CategoryTheory.Hochschild.free_exact`: exactness in positive degrees.
-/

open Function TensorProduct DirectSum Opposite

universe u v w

noncomputable section

namespace CategoryTheory.Hochschild

open Classical

open ArrowWord (mk)

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (p q : C)

/-- The free bimodule on the pair `(p, q)`: `(X, Y) ↦ C(p, Y) ⊗ C(X, q)`. -/
def freeBimodule : C ⥤ Cᵒᵖ ⥤ ModuleCat.{v} k where
  obj Y :=
    { obj := fun X => ModuleCat.of k ((p ⟶ Y) ⊗[k] (X.unop ⟶ q))
      map := fun f => ModuleCat.ofHom (LinearMap.lTensor _ (Linear.leftComp k q f.unop))
      map_id := fun X => ModuleCat.hom_ext <| TensorProduct.ext' fun u v => by
        simp
      map_comp := fun f g => ModuleCat.hom_ext <| TensorProduct.ext' fun u v => by
        simp }
  map g :=
    { app := fun X => ModuleCat.ofHom (LinearMap.rTensor _ (Linear.rightComp k p g))
      naturality := fun X X' f => ModuleCat.hom_ext <| TensorProduct.ext' fun u v => rfl }
  map_id Y := NatTrans.ext <| funext fun X => ModuleCat.hom_ext <| TensorProduct.ext' fun u v => by
    simp
  map_comp f g := NatTrans.ext <| funext fun X => ModuleCat.hom_ext <|
    TensorProduct.ext' fun u v => by
      simp

instance : Linear.IsBimodule k (freeBimodule k p q) where
  map_add f g := ModuleCat.hom_ext <| TensorProduct.ext' fun u v =>
    (congrArg (· ⊗ₜ[k] v) (Preadditive.comp_add _ _ _ u f g)).trans (TensorProduct.add_tmul _ _ _)
  map_smul r f := ModuleCat.hom_ext <| TensorProduct.ext' fun u v =>
    (congrArg (· ⊗ₜ[k] v) (Linear.comp_smul _ _ _ u r f)).trans
      (TensorProduct.smul_tmul' _ _ _).symm
  map_op_add f g := ModuleCat.hom_ext <| TensorProduct.ext' fun u v =>
    (congrArg (u ⊗ₜ[k] ·) (Preadditive.add_comp _ _ _ f g v)).trans (TensorProduct.tmul_add _ _ _)
  map_op_smul r f := ModuleCat.hom_ext <| TensorProduct.ext' fun u v =>
    (congrArg (u ⊗ₜ[k] ·) (Linear.smul_comp _ _ _ r f v)).trans (TensorProduct.tmul_smul _ _ _)

/-- An element `u ⊗ v` of the free bimodule. -/
def freeTmul {X Y : C} : (p ⟶ Y) →ₗ[k] (X ⟶ q) →ₗ[k]
    ((freeBimodule k p q).obj Y).obj (op X) :=
  TensorProduct.mk k _ _

/-- The square-zero extension of `C` by the free bimodule. -/
abbrev FreeExt : Type u := Extension k (freeBimodule k p q)

variable {m : ℕ}

/-- The tuple of objects with `q` put after the first one. -/
def splitTuple (c : Fin (m + 1) → C) : Fin (m + 2) → C :=
  Fin.cons (c 0) (Fin.cons q (Fin.tail c))

omit [Category.{v} C] in
/-- The objects after those of the split tuple are those after those of the tuple. -/
theorem splitTuple_succ_add_one (c : Fin (m + 1) → C) (j : Fin (m + 1)) :
    splitTuple q c (j.succ + 1) = c (j + 1) := by
  induction j using Fin.lastCases with
  | last => simp [splitTuple]
  | cast i =>
    rw [show i.castSucc.succ + 1 = i.succ.succ by
      rw [Fin.succ_castSucc, Fin.coeSucc_eq_succ]]
    simp [splitTuple, Fin.tail]

omit [Category.{v} C] in
/-- The object after the first one of the split tuple is `q`. -/
theorem splitTuple_zero_add_one (c : Fin (m + 1) → C) :
    splitTuple q c (0 + 1) = q := by
  rw [show (0 + 1 : Fin (m + 2)) = Fin.succ 0 from zero_add 1]
  rfl

/-- The entries after splitting: the second half of the first factor and the old ones. -/
def splitEntries (c : Fin (m + 1) → C) : (c (0 + 1) ⟶ q) →ₗ[k]
    (⨂[k] i : Fin m, (c (i.succ + 1) ⟶ c i.succ)) →ₗ[k]
      ⨂[k] i : Fin (m + 1), (splitTuple q c (i.succ + 1) ⟶ splitTuple q c i.succ) :=
  PiTensorProduct.lift.toLinearMap ∘ₗ
    ((PiTensorProduct.tprod k).compLinearMap fun i : Fin (m + 1) =>
      Linear.leftComp k (splitTuple q c i.succ)
        (eqToHom (splitTuple_succ_add_one q c i))).curryLeft

/-- The splitting of the first factor: `(u ⊗ v) ⊗ a ↦ (u ⊗ 1) ⊗ v ⊗ a`. -/
def freeSplit (m : ℕ) : CoeffChains k (freeBimodule k p q) m →ₗ[k]
    CoeffChains k (freeBimodule k p q) (m + 1) :=
  DirectSum.toModule k _ _ fun c => TensorProduct.lift <| TensorProduct.lift <|
    (LinearMap.llcomp (σ₁₂ := RingHom.id k) (σ₂₃ := RingHom.id k) (σ₁₃ := RingHom.id k)
        k _ _ _).compl₁₂
      ((LinearMap.llcomp (σ₁₂ := RingHom.id k) (σ₂₃ := RingHom.id k) (σ₁₃ := RingHom.id k) k _ _ _
          (DirectSum.lof k _
            (fun c : Fin (m + 2) → C => ((freeBimodule k p q).obj (c 0)).obj (op (c (0 + 1))) ⊗[k]
              (⨂[k] i : Fin (m + 1), (c (i.succ + 1) ⟶ c i.succ))) (splitTuple q c))) ∘ₗ
        (TensorProduct.mk k _ _) ∘ₗ
        (freeTmul k p q (Y := c 0)).flip (eqToHom (splitTuple_zero_add_one q c)))
      (splitEntries k q c)

/-- The entries after splitting of given entries. -/
theorem splitEntries_tprod (c : Fin (m + 1) → C) (v : c (0 + 1) ⟶ q)
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) :
    splitEntries k q c v (PiTensorProduct.tprod k a) = PiTensorProduct.tprod k
      fun i => eqToHom (splitTuple_succ_add_one q c i) ≫
        (Fin.cons v a : ∀ i : Fin (m + 1), c (i + 1) ⟶ splitTuple q c i.succ) i := by
  exact (PiTensorProduct.lift.tprod _).trans rfl

/-- The splitting of a generating chain. -/
theorem freeSplit_coeff (c : Fin (m + 1) → C) (u : p ⟶ c 0) (v : c (0 + 1) ⟶ q)
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) :
    freeSplit k p q m (coeff k (freeBimodule k p q) c (freeTmul k p q u v) a) =
      coeff k (freeBimodule k p q) (splitTuple q c)
        (freeTmul k p q u (eqToHom (splitTuple_zero_add_one q c)))
        fun i => eqToHom (splitTuple_succ_add_one q c i) ≫
          (Fin.cons v a : ∀ i : Fin (m + 1), c (i + 1) ⟶ splitTuple q c i.succ) i := by
  refine (DirectSum.toModule_lof k c _).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => DirectSum.lof k _
    (fun c : Fin (m + 2) → C => ((freeBimodule k p q).obj (c 0)).obj (op (c (0 + 1))) ⊗[k]
      (⨂[k] i : Fin (m + 1), (c (i.succ + 1) ⟶ c i.succ))) (splitTuple q c)
    (freeTmul k p q (Y := splitTuple q c 0) u (eqToHom (splitTuple_zero_add_one q c)) ⊗ₜ t))
    (splitEntries_tprod k q c v a))
  rfl

/-- A morphism of `C` as a morphism of `C + M`. -/
def ofC {X Y : C} (f : X ⟶ Y) :
    (Extension.mk X : FreeExt k p q) ⟶ Extension.mk Y :=
  (f, 0)

/-- An element `u ⊗ v` of the bimodule as a morphism of `C + M`. -/
def ofFree {X Y : C} (u : p ⟶ Y) (v : X ⟶ q) :
    (Extension.mk X : FreeExt k p q) ⟶ Extension.mk Y :=
  (0, freeTmul k p q u v)

/-- Transport of objects does not change the word of a morphism of `C`. -/
theorem mk_ofC_eqToHom {X X' Y : C} (h : X' = X) (f : X ⟶ Y) :
    mk (ofC k p q (eqToHom h ≫ f)) = mk (ofC k p q f) := by
  subst h; simp

/-- Transport of objects does not change the word of a morphism of `C`. -/
theorem mk_ofC_comp_eqToHom {X Y Y' : C} (f : X ⟶ Y) (h : Y = Y') :
    mk (ofC k p q (f ≫ eqToHom h)) = mk (ofC k p q f) := by
  subst h; simp

/-- The word of a split element does not depend on the name of its middle object. -/
theorem mk_ofFree_eqToHom {X Y : C} (u : p ⟶ Y) (h : X = q) :
    mk (ofFree k p q u (eqToHom h)) = mk (ofFree k p q u (𝟙 q)) := by
  subst h; simp

/-- Acting on `u ⊗ v` from the source. -/
theorem ofC_comp_ofFree {W X Y : C} (w : W ⟶ X) (u : p ⟶ Y) (v : X ⟶ q) :
    ofC k p q w ≫ ofFree k p q u v = ofFree k p q u (w ≫ v) := by
  refine Prod.ext ((Extension.comp_fst _ _).trans Limits.comp_zero) ?_
  rw [Extension.comp_snd]
  show ((freeBimodule k p q).map (0 : X ⟶ Y)).app (op W) 0 +
    ((freeBimodule k p q).obj Y).map w.op (freeTmul k p q u v) = _
  rw [map_zero, zero_add]
  rfl

/-- Acting on `u ⊗ v` from the target. -/
theorem ofFree_comp_ofC {X Y Z : C} (u : p ⟶ Y) (v : X ⟶ q) (w : Y ⟶ Z) :
    ofFree k p q u v ≫ ofC k p q w = ofFree k p q (u ≫ w) v := by
  refine Prod.ext ((Extension.comp_fst _ _).trans Limits.zero_comp) ?_
  rw [Extension.comp_snd]
  show ((freeBimodule k p q).map w).app (op X) (freeTmul k p q u v) +
    ((freeBimodule k p q).obj Z).map (0 : X ⟶ Y).op 0 = _
  rw [map_zero, add_zero]
  rfl

/-- The string of a generating chain. -/
theorem toExtension_free_coeff (c : Fin (m + 1) → C) (u : p ⟶ c 0) (v : c (0 + 1) ⟶ q)
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) :
    toExtension k (freeBimodule k p q) m
        (coeff k (freeBimodule k p q) c (freeTmul k p q u v) a) =
      of k (fun i => (Extension.mk (c i) : FreeExt k p q))
        (Fin.cons (ofFree k p q u v) fun i => ofC k p q (a i)) :=
  toExtension_coeff k _ c _ a

/-- A string with split first entry is the splitting of the unsplit one. -/
theorem fromExtension_eq_freeSplit {c₁ : Fin (m + 2) → FreeExt k p q}
    (a₁ : ∀ i, c₁ (i + 1) ⟶ c₁ i) {c₂ : Fin (m + 1) → FreeExt k p q}
    (a₂ : ∀ i, c₂ (i + 1) ⟶ c₂ i) {X Y : C} (u : p ⟶ Y) (v : X ⟶ q)
    (h₀ : mk (a₂ 0) = mk (ofFree k p q u v)) (hC : ∀ i : Fin m, (a₂ i.succ).2 = 0)
    (k₀ : mk (a₁ 0) = mk (ofFree k p q u (𝟙 q))) (k₁ : mk (a₁ (Fin.succ 0)) = mk (ofC k p q v))
    (h : ∀ i : Fin m, mk (a₁ i.succ.succ) = mk (a₂ i.succ)) :
    fromExtension k (freeBimodule k p q) (m + 1) (of k c₁ a₁) =
      freeSplit k p q m (fromExtension k (freeBimodule k p q) m (of k c₂ a₂)) := by
  obtain ⟨e₁, e₂⟩ := ArrowWord.eq_of_mk_eq h₀
  obtain rfl : (c₂ (0 + 1)).base = X := congrArg Extension.base e₁
  obtain rfl : (c₂ 0).base = Y := congrArg Extension.base e₂
  have ha : a₂ 0 = ofFree k p q u v := ArrowWord.mk_injective h₀
  set c : Fin (m + 1) → C := fun i => (c₂ i).base
  set b : ∀ i : Fin (m + 1), splitTuple q c (i.succ + 1) ⟶ splitTuple q c i.succ :=
    fun i => eqToHom (splitTuple_succ_add_one q c i) ≫
      (Fin.cons v (fun i => (a₂ i.succ).1) : ∀ i : Fin (m + 1), c (i + 1) ⟶ splitTuple q c i.succ) i
  have hT : of k c₁ a₁ = of k (fun i => (Extension.mk (splitTuple q c i) : FreeExt k p q))
      (Fin.cons (ofFree k p q (Y := splitTuple q c 0) u (eqToHom (splitTuple_zero_add_one q c)))
        fun i => ofC k p q (b i)) := by
    refine of_ext k (Fin.cases ?_ (Fin.cases ?_ fun i => ?_))
    · rw [Fin.cons_zero, k₀]
      exact (mk_ofFree_eqToHom k p q u _).symm
    · rw [Fin.cons_succ, k₁]
      exact (mk_ofC_eqToHom k p q _ v).symm
    · rw [Fin.cons_succ, h i]
      refine Eq.trans ?_ (mk_ofC_eqToHom k p q _ _).symm
      exact congrArg mk (Prod.ext rfl (hC i))
  rw [hT, fromExtension_of k (freeBimodule k p q) c₂ a₂,
    show (a₂ 0).2 = freeTmul k p q u v by rw [ha]; rfl]
  refine Eq.trans ?_ (freeSplit_coeff k p q c u v _).symm
  exact (fromExtension_of k _ _ _).trans rfl

/-- The string of `C + M` of a generating chain. -/
def freeString (c : Fin (m + 1) → C) (u : p ⟶ c 0) (v : c (0 + 1) ⟶ q)
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) :
    ∀ i : Fin (m + 1), (Extension.mk (c (i + 1)) : FreeExt k p q) ⟶ (Extension.mk (c i)) :=
  Fin.cons (ofFree k p q u v) fun i => ofC k p q (a i)

/-- The string of `C + M` of a split generating chain. -/
def splitString (c : Fin (m + 1) → C) (u : p ⟶ c 0) (v : c (0 + 1) ⟶ q)
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) :
    ∀ i : Fin (m + 2), (Extension.mk (splitTuple q c (i + 1)) : FreeExt k p q) ⟶
      (Extension.mk (splitTuple q c i)) :=
  freeString k p q (splitTuple q c) u (eqToHom (splitTuple_zero_add_one q c)) fun i =>
    eqToHom (splitTuple_succ_add_one q c i) ≫
      (Fin.cons v a : ∀ i : Fin (m + 1), c (i + 1) ⟶ splitTuple q c i.succ) i

/-- The string of a split chain. -/
theorem toExtension_freeSplit (c : Fin (m + 1) → C) (u : p ⟶ c 0) (v : c (0 + 1) ⟶ q)
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) :
    toExtension k (freeBimodule k p q) (m + 1) (freeSplit k p q m
        (coeff k (freeBimodule k p q) c (freeTmul k p q u v) a)) =
      of k (fun i => (Extension.mk (splitTuple q c i) : FreeExt k p q))
        (splitString k p q c u v a) :=
  (congrArg _ (freeSplit_coeff k p q c u v a)).trans
    (toExtension_free_coeff k p q (splitTuple q c) _ _ _)

/-- The words of a string. -/
abbrev freeWord (c : Fin (m + 1) → C) (u : p ⟶ c 0) (v : c (0 + 1) ⟶ q)
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) : ℕ → ArrowWord (FreeExt k p q) :=
  word (fun i => (Extension.mk (c i) : FreeExt k p q)) (freeString k p q c u v a)

/-- The words of a split string. -/
abbrev splitWord (c : Fin (m + 1) → C) (u : p ⟶ c 0) (v : c (0 + 1) ⟶ q)
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) : ℕ → ArrowWord (FreeExt k p q) :=
  word (fun i => (Extension.mk (splitTuple q c i) : FreeExt k p q)) (splitString k p q c u v a)

/-- The first word of a string is the element of the bimodule. -/
theorem freeWord_zero (c : Fin (m + 1) → C) (u : p ⟶ c 0) (v : c (0 + 1) ⟶ q)
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) :
    freeWord k p q c u v a 0 = mk (ofFree k p q u v) := by
  rw [freeWord, word, dif_pos (by omega)]
  rfl

/-- A later word of a string is one of its morphisms of `C`. -/
theorem freeWord_succ (c : Fin (m + 1) → C) (u : p ⟶ c 0) (v : c (0 + 1) ⟶ q)
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) (i : Fin m) :
    freeWord k p q c u v a ((i : ℕ) + 1) = mk (ofC k p q (a i)) := by
  rw [freeWord, word, dif_pos (by omega)]
  rfl

/-- The first word of a split string. -/
theorem splitWord_zero (c : Fin (m + 1) → C) (u : p ⟶ c 0) (v : c (0 + 1) ⟶ q)
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) :
    splitWord k p q c u v a 0 = mk (ofFree k p q u (𝟙 q)) := by
  rw [splitWord, word, dif_pos (by omega)]
  exact mk_ofFree_eqToHom k p q u _

/-- The second word of a split string. -/
theorem splitWord_one (c : Fin (m + 1) → C) (u : p ⟶ c 0) (v : c (0 + 1) ⟶ q)
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) :
    splitWord k p q c u v a 1 = mk (ofC k p q v) := by
  rw [splitWord, word, dif_pos (by omega)]
  exact mk_ofC_eqToHom k p q _ v

/-- The other words of a split string are those of the string. -/
theorem splitWord_add_two (c : Fin (m + 1) → C) (u : p ⟶ c 0) (v : c (0 + 1) ⟶ q)
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) (l : ℕ) :
    splitWord k p q c u v a (l + 2) = freeWord k p q c u v a (l + 1) := by
  unfold splitWord freeWord word
  by_cases hl : l + 1 < m + 1
  · rw [dif_pos hl, dif_pos (by omega)]
    exact mk_ofC_eqToHom k p q _ (a ⟨l, by omega⟩)
  · rw [dif_neg hl, dif_neg (by omega)]

/-- The first face of a split chain is the chain. -/
theorem face_zero_freeSplit (c : Fin (m + 1) → C) (u : p ⟶ c 0) (v : c (0 + 1) ⟶ q)
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) :
    fromExtension k (freeBimodule k p q) m (face k (FreeExt k p q) 0
        (toExtension k (freeBimodule k p q) (m + 1) (freeSplit k p q m
          (coeff k (freeBimodule k p q) c (freeTmul k p q u v) a)))) =
      coeff k (freeBimodule k p q) c (freeTmul k p q u v) a := by
  obtain ⟨c₁, a₁, e, hw⟩ := face_of k (0 : Fin (m + 2))
    (fun i => (Extension.mk (splitTuple q c i) : FreeExt k p q)) (splitString k p q c u v a)
  rw [toExtension_freeSplit, e]
  have hX : of k c₁ a₁ = of k (fun i => (Extension.mk (c i) : FreeExt k p q))
      (freeString k p q c u v a) := by
    refine of_ext k (Fin.cases ?_ fun i => ?_)
    · rw [hw]
      show splitWord k p q c u v a 1 * splitWord k p q c u v a 0 = mk (ofFree k p q u v)
      rw [splitWord_one, splitWord_zero, ArrowWord.mk_mul_mk, ofC_comp_ofFree, Category.comp_id]
    · rw [hw]
      show faceWord (m + 1) 0 (splitWord k p q c u v a) ((i : ℕ) + 1) = mk (ofC k p q (a i))
      simp only [faceWord, Nat.zero_lt_succ, if_true, mergeWord, Nat.not_lt_zero, if_false,
        Nat.succ_ne_zero]
      rw [splitWord_add_two, freeWord_succ]
  rw [hX, fromExtension_of]
  rfl

/-- A face after the first of a split string keeps the later words of the face of the string. -/
theorem faceWord_splitWord (c : Fin (m + 2) → C) (u : p ⟶ c 0) (v : c (0 + 1) ⟶ q)
    (a : ∀ i : Fin (m + 1), c (i.succ + 1) ⟶ c i.succ) (j l : ℕ) :
    faceWord (m + 2) (j + 1) (splitWord k p q c u v a) (l + 2) =
      faceWord (m + 1) j (freeWord k p q c u v a) (l + 1) := by
  unfold faceWord
  simp only [Nat.add_lt_add_iff_right]
  split_ifs with h
  · unfold mergeWord
    split_ifs with h₁ h₂ h₃ h₄ h₅ <;> first
      | (exfalso; omega)
      | exact splitWord_add_two k p q c u v a l
      | exact splitWord_add_two k p q c u v a (l + 1)
      | (obtain rfl : l + 1 = j := by omega
         exact congrArg₂ _ (splitWord_add_two k p q c u v a (l + 1))
           (splitWord_add_two k p q c u v a l))
  · simp only [closeWord, if_neg (Nat.succ_ne_zero _)]
    exact splitWord_add_two k p q c u v a l

/-- The first two words of a face after the first of a split string, and the first one of the
face of the string, are split alike. -/
theorem exists_split_faceWord (c : Fin (m + 2) → C) (u : p ⟶ c 0) (v : c (0 + 1) ⟶ q)
    (a : ∀ i : Fin (m + 1), c (i.succ + 1) ⟶ c i.succ) (j : Fin (m + 2)) :
    ∃ (X Y : C) (u' : p ⟶ Y) (v' : X ⟶ q),
      faceWord (m + 1) j (freeWord k p q c u v a) 0 = mk (ofFree k p q u' v') ∧
      faceWord (m + 2) ((j : ℕ) + 1) (splitWord k p q c u v a) 0 = mk (ofFree k p q u' (𝟙 q)) ∧
      faceWord (m + 2) ((j : ℕ) + 1) (splitWord k p q c u v a) 1 = mk (ofC k p q v') := by
  have hlast : ((Fin.last m).succ + 1 : Fin (m + 2)) = 0 := by simp
  have hone : ((0 : Fin (m + 1)).succ : Fin (m + 2)) = 0 + 1 := by simp
  simp only [faceWord, Nat.add_lt_add_iff_right]
  rcases Nat.lt_or_ge (j : ℕ) (m + 1) with hj | hj
  · rw [if_pos hj, if_pos hj]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj0
    · have hw : freeWord k p q c u v a 1 =
          mk (ofC k p q (a 0 ≫ eqToHom (congrArg c hone))) := by
        rw [mk_ofC_comp_eqToHom]
        exact freeWord_succ k p q c u v a 0
      refine ⟨_, _, u, (a 0 ≫ eqToHom (congrArg c hone)) ≫ v, ?_, ?_, ?_⟩
      · simp only [mergeWord, hj0, lt_irrefl, if_false, if_true, zero_add]
        rw [hw, freeWord_zero, ArrowWord.mk_mul_mk, ofC_comp_ofFree]
      · simp only [mergeWord, hj0, zero_add, Nat.zero_lt_one, if_true]
        exact splitWord_zero k p q c u v a
      · simp only [mergeWord, hj0, zero_add, lt_irrefl, if_false, if_true]
        rw [splitWord_add_two k p q c u v a 0, splitWord_one, hw, ArrowWord.mk_mul_mk]
        exact congrArg mk (Prod.ext rfl (by simp [Extension.comp_snd, ofC]; exact map_zero _))
    · refine ⟨_, _, u, v, ?_, ?_, ?_⟩
      · rw [mergeWord, if_pos hj0, freeWord_zero]
      · rw [mergeWord, if_pos (by omega), splitWord_zero]
      · rw [mergeWord, if_pos (by omega), splitWord_one]
  · rw [if_neg (by omega), if_neg (by omega)]
    have hw : freeWord k p q c u v a (m + 1) =
        mk (ofC k p q (eqToHom (congrArg c hlast.symm) ≫ a (Fin.last m))) := by
      rw [mk_ofC_eqToHom]
      exact freeWord_succ k p q c u v a (Fin.last m)
    refine ⟨_, _, u ≫ (eqToHom (congrArg c hlast.symm) ≫ a (Fin.last m)), v, ?_, ?_, ?_⟩
    · rw [closeWord, if_pos rfl, freeWord_zero, hw, ArrowWord.mk_mul_mk, ofFree_comp_ofC]
    · rw [closeWord, if_pos rfl, splitWord_zero, splitWord_add_two, hw, ArrowWord.mk_mul_mk,
        ofFree_comp_ofC]
    · rw [closeWord, if_neg Nat.one_ne_zero, splitWord_one]

/-- The other faces commute with the splitting. -/
theorem face_succ_freeSplit (j : Fin (m + 2)) (c : Fin (m + 2) → C) (u : p ⟶ c 0)
    (v : c (0 + 1) ⟶ q) (a : ∀ i : Fin (m + 1), c (i.succ + 1) ⟶ c i.succ) :
    fromExtension k (freeBimodule k p q) (m + 1) (face k (FreeExt k p q) j.succ
        (toExtension k (freeBimodule k p q) (m + 2) (freeSplit k p q (m + 1)
          (coeff k (freeBimodule k p q) c (freeTmul k p q u v) a)))) =
      freeSplit k p q m (fromExtension k (freeBimodule k p q) m
        (face k (FreeExt k p q) j (toExtension k (freeBimodule k p q) (m + 1)
          (coeff k (freeBimodule k p q) c (freeTmul k p q u v) a)))) := by
  obtain ⟨c₁, a₁, e₁, hw₁⟩ := face_of k j.succ
    (fun i => (Extension.mk (splitTuple q c i) : FreeExt k p q)) (splitString k p q c u v a)
  obtain ⟨c₂, a₂, e₂, hw₂, -, hC⟩ := exists_face_of k (freeBimodule k p q) j
    (fun i => (Extension.mk (c i) : FreeExt k p q)) (freeString k p q c u v a) rfl fun i => rfl
  obtain ⟨X, Y, u', v', h₀, k₀, k₁⟩ := exists_split_faceWord k p q c u v a j
  rw [toExtension_freeSplit, e₁,
    show toExtension k (freeBimodule k p q) (m + 1) (coeff k (freeBimodule k p q) c
      (freeTmul k p q u v) a) = of k (fun i => (Extension.mk (c i) : FreeExt k p q))
        (freeString k p q c u v a) from toExtension_free_coeff k p q c u v a, e₂]
  refine fromExtension_eq_freeSplit k p q a₁ a₂ u' v' ((hw₂ 0).trans h₀) hC ((hw₁ 0).trans k₀)
    ((hw₁ _).trans k₁) fun i => (hw₁ _).trans ?_
  exact (faceWord_splitWord k p q c u v a j i).trans (hw₂ i.succ).symm

/-- **The contraction**: in positive degrees `b s + s b` is the identity. -/
theorem free_homotopy (m : ℕ) :
    coeffDifferential k (freeBimodule k p q) (m + 1) ∘ₗ freeSplit k p q (m + 1) +
      freeSplit k p q m ∘ₗ coeffDifferential k (freeBimodule k p q) m = LinearMap.id := by
  refine DirectSum.linearMap_ext k fun c => TensorProduct.ext' fun x t => ?_
  induction t using PiTensorProduct.induction_on with
  | add s t hs ht => rw [TensorProduct.tmul_add, map_add, map_add, hs, ht]
  | smul_tprod r a =>
    rw [TensorProduct.tmul_smul, map_smul, map_smul]
    congr 1
    induction x using TensorProduct.induction_on with
    | zero => erw [TensorProduct.zero_tmul, map_zero, map_zero]
    | add x y hx hy =>
      erw [TensorProduct.add_tmul, map_add, map_add]
      exact congrArg₂ _ hx hy
    | tmul u v =>
      have key : coeffDifferential k (freeBimodule k p q) (m + 1)
            (freeSplit k p q (m + 1) (coeff k (freeBimodule k p q) c (freeTmul k p q u v) a)) +
          freeSplit k p q m (coeffDifferential k (freeBimodule k p q) m
            (coeff k (freeBimodule k p q) c (freeTmul k p q u v) a)) =
          coeff k (freeBimodule k p q) c (freeTmul k p q u v) a := by
        simp only [coeffDifferential, differential, LinearMap.comp_apply, LinearMap.sum_apply,
          LinearMap.smul_apply, map_sum, map_smul]
        rw [Fin.sum_univ_succ, face_zero_freeSplit, add_assoc, ← Finset.sum_add_distrib]
        simp [face_succ_freeSplit, pow_succ, ← add_smul]
      exact key

/-- The complex with coefficients in a free bimodule is exact in positive degrees. -/
theorem free_exact (m : ℕ) :
    Exact (coeffDifferential k (freeBimodule k p q) (m + 1))
      (coeffDifferential k (freeBimodule k p q) m) := by
  intro z
  constructor
  · intro hz
    refine ⟨freeSplit k p q (m + 1) z, ?_⟩
    have := LinearMap.congr_fun (free_homotopy k p q m) z
    simpa [hz] using this
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun (coeffDifferential_comp k (freeBimodule k p q) m) y

end CategoryTheory.Hochschild
