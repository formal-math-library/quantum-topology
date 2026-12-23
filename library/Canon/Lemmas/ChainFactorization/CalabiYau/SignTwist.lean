/-
Other sign conventions for extended Calabi–Yau categories.
-/
import Canon.ChainFactorization.CalabiYau.Extended
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Twisting the operations by signs

For exponents `e` and `p`, multiply the operation on a path of `l` objects by `(-1)^(e l)`, the
units by `(-1)^e`, the pairing and copairing by `(-1)^p`.  The result satisfies the same laws, so
such signs are a matter of convention and are pinned only by examples.

* `SignTwist.twistCalabiYau`, `SignTwist.twistFunctor`: the twisted category and its functor.
-/

universe u

noncomputable section

namespace ChainFactorization.SignTwist

open CategoryTheory

variable {K : Type u} [Field K] {d : ℤ} {L : Type u}

/-- The exponent of the sign of a disc. -/
def discTwist (e p : ℤ) : Disc L → ℤ
  | .mult M _ => e * (M.length : ℤ)
  | .unit _ => e
  | .pairing _ _ => p
  | .copairing _ _ => p

section Signs

variable {A B C D : Type u} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]

/-- Two signs of one parity cancel. -/
theorem two_signs {i j : ℤ} {f : C →ₗ[K] D} {g : B →ₗ[K] C} {h : A →ₗ[K] B} {x : A} {y : D}
    (hij : Even (i + j)) (e : f (g (h x)) = y) :
    (((i.negOnePow : ℤ) • f) (g (((j.negOnePow : ℤ) • h) x))) = y := by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, map_zsmul, smul_smul, e,
    ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ hij, Units.val_one, one_smul]

/-- Signs keep a vanishing composite zero. -/
theorem two_signs_zero {i j : ℤ} {f : C →ₗ[K] D} {g : B →ₗ[K] C} {h : A →ₗ[K] B} {x : A}
    (e : f (g (h x)) = 0) :
    (((i.negOnePow : ℤ) • f) (g (((j.negOnePow : ℤ) • h) x))) = 0 := by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, map_zsmul, e, smul_zero, smul_zero]

/-- Signs move out of a composite. -/
theorem comp_signs {E : Type u} [AddCommGroup E] [Module K E] {i j : ℤ} (P : D →ₗ[K] E)
    (f : C →ₗ[K] D) (g : B →ₗ[K] C) (h : A →ₗ[K] B) :
    P ∘ₗ ((i.negOnePow : ℤ) • f) ∘ₗ g ∘ₗ ((j.negOnePow : ℤ) • h) =
      ((i + j).negOnePow : ℤ) • (P ∘ₗ f ∘ₗ g ∘ₗ h) := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul, smul_smul,
    ← Units.val_mul, ← Int.negOnePow_add, add_comm j i]

/-- Signs move out of a term of the relation. -/
theorem relation_signs {E F : Type u} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    {i j m k : ℤ} {P : E →ₗ[K] F} {f : D →ₗ[K] E} {g : C →ₗ[K] D} {h : B →ₗ[K] C} {q : A →ₗ[K] B}
    (hm : Even (i + j - m)) :
    (k.negOnePow : ℤ) • (P ∘ₗ ((i.negOnePow : ℤ) • f) ∘ₗ g ∘ₗ ((j.negOnePow : ℤ) • h) ∘ₗ q) =
      (m.negOnePow : ℤ) • ((k.negOnePow : ℤ) • (P ∘ₗ f ∘ₗ g ∘ₗ h ∘ₗ q)) := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul, smul_smul,
    ← Units.val_mul, ← Int.negOnePow_add]
  rw [(Int.negOnePow_eq_iff (k + (j + i)) (m + k)).2 (by
    rw [show k + (j + i) - (m + k) = i + j - m by ring]; exact hm)]

/-- A common factor moves out of a double sum. -/
theorem neg_sums {n : ℤ} {f f' : ℕ → ℕ → A} {R : Finset ℕ}
    (e : ∀ r ∈ R, ∀ s ∈ R, f r s = n • f' r s) :
    (-∑ r ∈ R, ∑ s ∈ R, f r s) = n • (-∑ r ∈ R, ∑ s ∈ R, f' r s) := by
  simp only [smul_neg, Finset.smul_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl (e r hr))

/-- A common factor moves out of a case distinction. -/
theorem dite_smul {n : ℤ} {p : Prop} [Decidable p] {f f' : p → A} (e : ∀ hp, f hp = n • f' hp) :
    (if hp : p then f hp else 0) = n • (if hp : p then f' hp else 0) := by
  split_ifs with hp
  · exact e hp
  · exact (smul_zero _).symm

/-- Equal signs cancel in a composite. -/
theorem three_signs {E : Type u} [AddCommGroup E] [Module K E] {i : ℤ} {P : D →ₗ[K] E}
    {f : C →ₗ[K] D} {g : B →ₗ[K] C} {h : A →ₗ[K] B} {x : A} {y : E} (e : P (f (g (h x))) = y) :
    P (((i.negOnePow : ℤ) • f) (g (((i.negOnePow : ℤ) • h) x))) = y := by
  simp only [LinearMap.smul_apply, map_zsmul, smul_smul, e,
    ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨i, rfl⟩, Units.val_one, one_smul]

/-- Signs of one parity may be put on both sides. -/
theorem sign_both {E : Type u} [AddCommGroup E] [Module K E] {i j k : ℤ} {f : A →ₗ[K] E}
    {g : B →ₗ[K] E} {x : A} {y : B} (hij : Even (i - j)) (e : f x = k.negOnePow • g y) :
    (((i.negOnePow : ℤ) • f) x) = k.negOnePow • (((j.negOnePow : ℤ) • g) y) := by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, e, (Int.negOnePow_eq_iff i j).2 hij]
  simp only [Units.smul_def]
  exact smul_comm _ _ _

end Signs

variable (eT pT : ℤ) (Φ : UnitalExtendedCalabiYau.{u, u, u} K L d)

/-- The twisted action. -/
def twistAct (g : Disc L) (α : List (L × L)) : Φ.obj (α ++ g.source) →ₗ[K] Φ.obj (α ++ g.target) :=
  ((discTwist eT pT g).negOnePow : ℤ) • Φ.act g α

/-- The twisted action on an element. -/
theorem twistAct_apply (g : Disc L) (α : List (L × L)) (x : Φ.obj (α ++ g.source)) :
    twistAct eT pT Φ g α x = ((discTwist eT pT g).negOnePow : ℤ) • Φ.act g α x := rfl

/-- The twisted action between intervals. -/
theorem twist_actBetween (g : Disc L) (α β : List (L × L)) :
    Φ.toIntervalFunctor.actBetween (twistAct eT pT Φ) g α β =
      ((discTwist eT pT g).negOnePow : ℤ) • Φ.toIntervalFunctor.actBetween Φ.act g α β := by
  ext x
  simp [IntervalFunctor.actBetween, twistAct_apply]

/-- The twisted unit. -/
theorem twist_unitAfter (a : L) (α : List (L × L)) :
    Φ.toIntervalFunctor.unitAfter (twistAct eT pT Φ) a α =
      ((discTwist eT pT (.unit a)).negOnePow : ℤ) • Φ.toIntervalFunctor.unitAfter Φ.act a α :=
  rfl

/-- The twisted closed operation. -/
theorem twist_closed (M : List L) (h : 3 ≤ M.length) (α : List (L × L)) :
    Φ.toIntervalFunctor.closedOperation (twistAct eT pT Φ) M h α =
      ((pT + eT * (M.length : ℤ)).negOnePow : ℤ) •
        Φ.toIntervalFunctor.closedOperation Φ.act M h α := by
  simp only [IntervalFunctor.closedOperation, twist_actBetween]
  exact comp_signs _ _ _ _

/-- The twist passes through the relation of the discs. -/
theorem twist_boundary : ∀ (g : Disc L) (α : List (L × L)),
    Φ.toIntervalFunctor.discBoundary (twistAct eT pT Φ) g α =
      ((discTwist eT pT g).negOnePow : ℤ) • Φ.toIntervalFunctor.discBoundary Φ.act g α
  | .mult M h, α => by
    refine neg_sums fun r _ s _ => dite_smul fun hrs => ?_
    have hl : ((outer M r s).length : ℤ) + (block M r s).length = M.length + 2 := by
      have : (outer M r s).length + (block M r s).length = M.length + 2 := by
        simp [outer, block]; omega
      exact_mod_cast this
    simp only [IntervalFunctor.relationTerm, twist_actBetween]
    refine relation_signs ⟨eT, ?_⟩
    simp only [discTwist]
    linear_combination eT * hl
  | .unit _, _ => (smul_zero _).symm
  | .pairing _ _, _ => (smul_zero _).symm
  | .copairing _ _, _ => (smul_zero _).symm

/-- The twisted category. -/
def twistCalabiYau : UnitalExtendedCalabiYau.{u, u, u} K L d where
  toIntervalFunctor := Φ.toIntervalFunctor
  act := twistAct eT pT Φ
  act_mem g α {_ _} hx := zsmul_mem (Φ.act_mem g α hx) _
  d_act g α x := by
    rw [twist_boundary, LinearMap.smul_apply, twistAct_apply, twistAct_apply, map_zsmul, Φ.d_act,
      smul_add]
    congr 1
    simp only [Units.smul_def]
    module
  act_perm g {α β} σ x := by rw [twistAct_apply, twistAct_apply, map_zsmul, Φ.act_perm]
  act_comparison g γ α {p x} y hx := by
    rw [twistAct_apply, twistAct_apply, TensorProduct.tmul_smul, map_zsmul, map_zsmul,
      Φ.act_comparison g γ α y hx]
    simp only [Units.smul_def]
    module
  act_act g h α x := by
    simp only [twist_actBetween, twistAct_apply, LinearMap.smul_apply, map_zsmul, Φ.act_act]
    simp only [Units.smul_def]
    module
  mult_unit_right a b α x :=
    two_signs (g := Φ.perm _) (h := Φ.toIntervalFunctor.unitAfter Φ.act b _)
      ⟨2 * eT, by simp [discTwist]; ring⟩ (Φ.mult_unit_right a b α x)
  mult_unit_left a b α x :=
    two_signs (g := Φ.perm _ ∘ₗ Φ.perm _) (h := Φ.toIntervalFunctor.unitAfter Φ.act a _)
      ⟨2 * eT, by simp [discTwist]; ring⟩ (Φ.mult_unit_left a b α x)
  mult_unit_higher M hM i hi e α x :=
    two_signs_zero (g := Φ.perm _ ∘ₗ Φ.perm _) (h := Φ.toIntervalFunctor.unitAfter Φ.act M[i] _)
      (Φ.mult_unit_higher M hM i hi e α x)
  pairing_symm a b α x :=
    congrArg (fun z => ((pT).negOnePow : ℤ) • z) (Φ.pairing_symm a b α x)
  zigzag a b α x := by
    have e := twist_actBetween eT pT Φ (.pairing a b) α [(a, b)]
    refine Eq.trans ?_ (three_signs (i := pT) (Φ.zigzag a b α x))
    exact congrArg (Φ.perm _) (LinearMap.congr_fun e _)
  cyclic a c M h h' α x := by
    rw [twist_closed, twist_closed]
    exact sign_both ⟨0, by simp⟩ (Φ.cyclic a c M h h' α x)

/-- The twist is functorial. -/
def twistFunctor :
    UnitalExtendedCalabiYau.{u, u, u} K L d ⥤ UnitalExtendedCalabiYau.{u, u, u} K L d where
  obj := twistCalabiYau eT pT
  map {Φ Ψ} f :=
    { app := f.app
      app_mem := f.app_mem
      d_app := f.d_app
      app_perm := f.app_perm
      app_comparison := f.app_comparison
      app_act := fun g α x =>
        (map_zsmul (f.app _) _ _).trans (congrArg _ (f.app_act g α x)) }

end ChainFactorization.SignTwist

end
