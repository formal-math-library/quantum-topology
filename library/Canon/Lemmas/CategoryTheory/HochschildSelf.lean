/-
The Hochschild complex of a linear category as the complex of its cyclic strings.
-/
import Canon.CategoryTheory.Linear.HochschildComplex

/-!
# The Hochschild complex of a category with coefficients in itself

For the bimodule `linearYoneda k C` a chain `x ⊗ a₁ ⊗ ⋯ ⊗ aₘ` with coefficients is a cyclic
string of morphisms of `C`, and the differential with coefficients is the differential of the
cyclic strings.

## Main results

* `CategoryTheory.Hochschild.selfCoeff`: cyclic strings as chains with coefficients in `C`.
* `CategoryTheory.Hochschild.selfCoeff_bijective`: it is bijective.
* `CategoryTheory.Hochschild.coeffDifferential_selfCoeff`: it commutes with the differentials.
-/

open Function TensorProduct DirectSum Opposite

universe u v w

noncomputable section

namespace CategoryTheory.Hochschild

open Classical

open ArrowWord (mk)

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {m : ℕ}

/-- A morphism as an element of the bimodule `C`. -/
def asBimodule (X Y : C) : (X ⟶ Y) ≃ₗ[k] ((linearYoneda k C).obj Y).obj (op X) :=
  LinearEquiv.refl k (X ⟶ Y)

/-- The tensor of the entries of a cyclic string, the first as an element of the bimodule. -/
def selfCoeffEntries {c : Fin (m + 1) → C} :
    MultilinearMap k (fun i => c (i + 1) ⟶ c i) (CoeffChains k (linearYoneda k C) m) :=
  LinearMap.uncurryLeft
    { toFun := fun x => ((DirectSum.lof k _
            (fun c : Fin (m + 1) → C => ((linearYoneda k C).obj (c 0)).obj (op (c (0 + 1))) ⊗[k]
              (⨂[k] i : Fin m, (c (i.succ + 1) ⟶ c i.succ))) c).comp
          (TensorProduct.mk k _ _ (asBimodule k _ _ x))).compMultilinearMap
            (PiTensorProduct.tprod k)
      map_add' := fun x y => MultilinearMap.ext fun a => by simp
      map_smul' := fun r x => MultilinearMap.ext fun a => by simp }

variable (m) in
/-- A cyclic string of `C` as a chain with coefficients in `C`. -/
def selfCoeff : Chains k C m →ₗ[k] CoeffChains k (linearYoneda k C) m :=
  DirectSum.toModule k _ _ fun _ => PiTensorProduct.lift (selfCoeffEntries k)

theorem selfCoeff_of (c : Fin (m + 1) → C) (a : ∀ i, c (i + 1) ⟶ c i) :
    selfCoeff k m (of k c a) = coeff k (linearYoneda k C) c (asBimodule k _ _ (a 0)) fun i =>
        a i.succ := by
  simp [selfCoeff, selfCoeffEntries, of, coeff]
  rfl

variable (m) in
/-- A chain with coefficients in `C` as a cyclic string. -/
def ofSelfCoeff : CoeffChains k (linearYoneda k C) m →ₗ[k] Chains k C m :=
  DirectSum.toModule k _ _ fun c => TensorProduct.lift
    (PiTensorProduct.lift.toLinearMap ∘ₗ (of k c).curryLeft ∘ₗ (asBimodule k _ _).symm.toLinearMap)

theorem ofSelfCoeff_coeff (c : Fin (m + 1) → C) (x : c (0 + 1) ⟶ c 0)
    (a : ∀ i : Fin m, c (i.succ + 1) ⟶ c i.succ) :
    ofSelfCoeff k m (coeff k (linearYoneda k C) c (asBimodule k _ _ x) a) =
        of k c (Fin.cons x a) := by
  simp [ofSelfCoeff, coeff]

theorem ofSelfCoeff_selfCoeff :
    ofSelfCoeff k m ∘ₗ selfCoeff k m = (LinearMap.id : Chains k C m →ₗ[k] Chains k C m) := by
  refine DirectSum.linearMap_ext k fun c => PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  show ofSelfCoeff k m (selfCoeff k m (of k c a)) = of k c a
  rw [selfCoeff_of, ofSelfCoeff_coeff]
  exact congrArg (of k c) (Fin.cons_self_tail a)

theorem selfCoeff_ofSelfCoeff : selfCoeff k m ∘ₗ ofSelfCoeff k m =
    (LinearMap.id : CoeffChains k (linearYoneda k C) m →ₗ[k] _) := by
  refine DirectSum.linearMap_ext k fun c => TensorProduct.ext' fun x t => ?_
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    rw [TensorProduct.tmul_smul, map_smul, map_smul]
    congr 1
    obtain ⟨x, rfl⟩ := (asBimodule k _ _).surjective x
    show selfCoeff k m (ofSelfCoeff k m (coeff k (linearYoneda k C) c (asBimodule k _ _ x) a)) =
      coeff k (linearYoneda k C) c (asBimodule k _ _ x) a
    rw [ofSelfCoeff_coeff, selfCoeff_of]
    rfl
  | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]

/-- Cyclic strings are the chains with coefficients in the category itself. -/
theorem selfCoeff_bijective :
    Function.Bijective (selfCoeff k m : Chains k C m → CoeffChains k (linearYoneda k C) m) :=
  Function.bijective_iff_has_inverse.2 ⟨ofSelfCoeff k m,
    LinearMap.congr_fun (ofSelfCoeff_selfCoeff k), LinearMap.congr_fun (selfCoeff_ofSelfCoeff k)⟩

/-- The morphism of `C` that a morphism of `C + C` stands for. -/
def total {X Y : Extension k (linearYoneda k C)} (f : X ⟶ Y) : X.base ⟶ Y.base :=
  f.1 + (asBimodule k X.base Y.base).symm f.2

/-- A product of two entries, one of them in `C`, stands for the composite. -/
theorem mk_total_comp {X Y X' Y' U V : Extension k (linearYoneda k C)} {f : X ⟶ Y} {g : X' ⟶ Y'}
    {h : U ⟶ V} (e : mk h = mk f * mk g) (hfg : f.2 = 0 ∨ g.2 = 0) :
    mk (total k h) = mk (total k f) * mk (total k g) := by
  by_cases hY : Y = X'
  · subst hY
    rw [ArrowWord.mk_mul_mk] at e
    obtain ⟨rfl, rfl⟩ := ArrowWord.eq_of_mk_eq e
    rw [ArrowWord.mk_injective e, ArrowWord.mk_mul_mk]
    refine congrArg mk ?_
    have key : ∀ (p : U.base ⟶ Y.base) (q : Y.base ⟶ V.base), p = 0 ∨ q = 0 →
        f.1 ≫ g.1 + (p ≫ g.1 + f.1 ≫ q) = (f.1 + p) ≫ (g.1 + q) := by
      rintro p q (rfl | rfl) <;> simp [Preadditive.add_comp, Preadditive.comp_add, add_comm]
    exact key ((asBimodule k U.base Y.base).symm f.2) ((asBimodule k Y.base V.base).symm g.2)
      (hfg.imp (fun h => by rw [h, map_zero]) fun h => by rw [h, map_zero])
  · exact absurd e (by
      show ArrowWord.of _ ≠ ArrowWord.mul (.of _) (.of _)
      simp [ArrowWord.mul, hY])

theorem mk_total_congr {X Y U V : Extension k (linearYoneda k C)} {f : X ⟶ Y} {h : U ⟶ V}
    (e : mk h = mk f) : mk (total k h) = mk (total k f) := by
  obtain ⟨rfl, rfl⟩ := ArrowWord.eq_of_mk_eq e
  rw [ArrowWord.mk_injective e]

/-- A face of a string of `C + C` stands for the face of the string of `C`. -/
theorem fromExtension_face (j : Fin (m + 2)) (c : Fin (m + 2) → C) (a : ∀ i, c (i + 1) ⟶ c i) :
    fromExtension k (linearYoneda k C) m (face k (Extension k (linearYoneda k C)) j
        (toExtension k (linearYoneda k C) (m + 1) (selfCoeff k (m + 1) (of k c a)))) =
      selfCoeff k m (face k C j (of k c a)) := by
  rw [selfCoeff_of, toExtension_coeff]
  set cE : Fin (m + 2) → Extension k (linearYoneda k C) := fun i => Extension.mk (c i)
  set aE : ∀ i, cE (i + 1) ⟶ cE i :=
    Fin.cons ((0, asBimodule k _ _ (a 0)) : cE (0 + 1) ⟶ cE 0) fun i => (a i.succ, 0)
  obtain ⟨c₁, a₁, e₁, hw₁, h₀, h⟩ :=
    exists_face_of k (linearYoneda k C) j cE aE rfl (fun i => rfl)
  obtain ⟨c₂, a₂, e₂, hw₂⟩ := face_of k j c a
  have htot : ∀ i, total k (aE i) = a i := Fin.cases (zero_add (a 0)) fun i => add_zero (a i.succ)
  have hC : ∀ p (hp : p < m + 2), 0 < p → (aE ⟨p, hp⟩).2 = 0 := fun p hp h0 => by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rfl
  have hword : ∀ p (hp : p < m + 2), word cE aE p = mk (aE ⟨p, hp⟩) ∧
      word c a p = mk (total k (aE ⟨p, hp⟩)) := fun p hp => by
    rw [word, word, dif_pos hp, dif_pos hp, htot]
    exact ⟨rfl, rfl⟩
  rw [e₁, e₂, fromExtension_of, selfCoeff_of]
  have hw' : ∀ l, mk (total k (a₁ l)) = mk (a₂ l) := fun l => by
    have hl := hw₁ l
    rw [hw₂ l]
    have := l.isLt
    simp only [faceWord] at hl ⊢
    split_ifs at hl ⊢ with h1
    · simp only [mergeWord] at hl ⊢
      split_ifs at hl ⊢ with h2 h3
      · rw [(hword _ (by omega)).1] at hl
        rw [(hword _ (by omega)).2]
        exact mk_total_congr k hl
      · rw [(hword _ (by omega)).1, (hword (j : ℕ) (by omega)).1] at hl
        rw [(hword _ (by omega)).2, (hword (j : ℕ) (by omega)).2]
        exact mk_total_comp k hl (.inl (hC _ _ (by omega)))
      · rw [(hword _ (by omega)).1] at hl
        rw [(hword _ (by omega)).2]
        exact mk_total_congr k hl
    · simp only [closeWord] at hl ⊢
      split_ifs at hl ⊢ with h2
      · rw [(hword 0 (by omega)).1, (hword (m + 1) (by omega)).1] at hl
        rw [(hword 0 (by omega)).2, (hword (m + 1) (by omega)).2]
        exact mk_total_comp k hl (.inr (hC _ _ (by omega)))
      · rw [(hword _ (by omega)).1] at hl
        rw [(hword _ (by omega)).2]
        exact mk_total_congr k hl
  obtain rfl : (fun i => (c₁ i).base) = c₂ := funext fun i => (ArrowWord.eq_of_mk_eq (hw' i)).2
  have hv : ∀ l, total k (a₁ l) = a₂ l := fun l => ArrowWord.mk_injective (hw' l)
  refine congrArg₂ (coeff k (linearYoneda k C) _) ?_ (funext fun i => ?_)
  · rw [← hv 0, total, h₀]
    exact ((congrArg _ (zero_add _)).trans ((asBimodule k _ _).apply_symm_apply _)).symm
  · rw [← hv i.succ, total]
    rw [h i, map_zero, add_zero]

/-- The identification commutes with the differentials. -/
theorem coeffDifferential_selfCoeff (z : Chains k C (m + 1)) :
    coeffDifferential k (linearYoneda k C) m (selfCoeff k (m + 1) z) =
      selfCoeff k m (differential k C m z) := by
  refine LinearMap.congr_fun (f := coeffDifferential k (linearYoneda k C) m ∘ₗ selfCoeff k (m + 1))
    (g := selfCoeff k m ∘ₗ differential k C m) ?_ z
  refine DirectSum.linearMap_ext k fun c => PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  show fromExtension k (linearYoneda k C) m (differential k (Extension k (linearYoneda k C)) m
      (toExtension k (linearYoneda k C) (m + 1) (selfCoeff k (m + 1) (of k c a)))) =
    selfCoeff k m (differential k C m (of k c a))
  simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    fromExtension_face]

end CategoryTheory.Hochschild
