/-
Permutations of the vertices of a simplex act by their sign.
-/
import Canon.Lemmas.ComplementaryLemmas.SimplexLoops.Prism
import Canon.Lemmas.ComplementaryLemmas.TotTower.Exact
import Mathlib.GroupTheory.Perm.Sign

/-!
# Permutations of the vertices of a simplex act by their sign

A permutation of the vertices of `Δᵐ` acts on the space `S(m)` of maps `Δᵐ → Z` that send the
boundary to the base point. On the group `πₙ S(m)`, `n ≥ 1`, an even permutation is the identity and
an odd one is the inverse.

## Main results

* `ComplementaryLemmas.basedHomotopyMap_reverseLoops`: reversing loops is the inverse on `πₙ(ΩX)`, `n ≥ 1`.
* `ComplementaryLemmas.basedHomotopyMap_simplexLoopsPerm`: permutations act by their sign.
-/

universe u

open CategoryTheory
open unitInterval

noncomputable section

namespace ComplementaryLemmas

/-- The map that reverses loops. -/
def reverseLoops (X : PointedTop.{u}) : pointedLoops X ⟶ pointedLoops X :=
  ⟨⟨fun p => (loopPath p).symm, Path.continuous_symm⟩, Path.refl_symm⟩

/-- Reversing loops is the inverse on the homotopy groups of positive degree of a loop space. -/
theorem basedHomotopyMap_reverseLoops (X : PointedTop.{u}) (n : ℕ)
    (x : HomotopyGroup (Fin (n + 1)) (pointedLoops X) (pointedLoops X).base) :
    basedHomotopyMap (reverseLoops X) (n + 1) x = x⁻¹ := by
  refine (HomotopyGroup.loopsEquiv (w := X.base) (n + 1)).injective ?_
  refine Eq.trans ?_ (map_inv (HomotopyGroup.loopsEquiv (w := X.base) (n + 1)) x).symm
  induction x using Quotient.inductionOn with
  | _ γ =>
    refine Eq.trans (congrArg Quotient.mk' (GenLoop.ext _ _ fun y => ?_))
      (HomotopyGroup.inv_spec (i := Fin.last (n + 1)) (p := GenLoop.ofLoops γ)).symm
    have h₁ : Fin.init (fun j => if j = Fin.last (n + 1) then σ (y (Fin.last (n + 1))) else y j) =
        Fin.init y := funext fun j => if_neg (Fin.castSucc_lt_last j).ne
    exact (congrArg₂ (fun a b => loopPath (X := X) (γ a) b) h₁ (if_pos rfl)).symm

/-- The map `Δᵐ → Δᵐ` that a permutation of the vertices defines. -/
def simplexPerm {m : ℕ} (f : Equiv.Perm (Fin m)) : C(stdSimplex ℝ (Fin m), stdSimplex ℝ (Fin m)) :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩

/-- The coordinates of the image of a point under a permutation of the vertices. -/
theorem simplexPerm_apply {m : ℕ} (f : Equiv.Perm (Fin m)) (w : stdSimplex ℝ (Fin m)) (i : Fin m) :
    simplexPerm f w (f i) = w i := by
  show stdSimplex.map f w (f i) = w i
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp only [f.injective.eq_iff, Finset.filter_eq', Finset.mem_univ, if_true, Finset.sum_singleton]

/-- The map that a permutation of the vertices of `Δᵐ` induces on `S(m)`. -/
def simplexLoopsPerm {m : ℕ} (Z : PointedTop.{u}) (f : Equiv.Perm (Fin (m + 1))) :
    simplexLoops m Z ⟶ simplexLoops m Z :=
  ⟨⟨fun g => ⟨g.1.comp (simplexPerm f),
      fun w ⟨i, hi⟩ => g.2 _ ⟨f i, (simplexPerm_apply f w i).trans hi⟩⟩,
    ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val).subtype_mk _⟩, rfl⟩

/-- Permutations act from the right on `S(m)`. -/
theorem simplexLoopsPerm_mul {m : ℕ} (Z : PointedTop.{u}) (f g : Equiv.Perm (Fin (m + 1))) :
    simplexLoopsPerm Z (f * g) = simplexLoopsPerm Z f ≫ simplexLoopsPerm Z g :=
  Subtype.ext (ContinuousMap.ext fun a => Subtype.ext (ContinuousMap.ext fun w =>
    congrArg a.1 (stdSimplex.map_comp_apply g f w).symm))

/-- The trivial permutation acts trivially. -/
theorem simplexLoopsPerm_one (m : ℕ) (Z : PointedTop.{u}) :
    simplexLoopsPerm Z (1 : Equiv.Perm (Fin (m + 1))) = 𝟙 _ :=
  Subtype.ext (ContinuousMap.ext fun a => Subtype.ext (ContinuousMap.ext fun w =>
    congrArg a.1 (stdSimplex.map_id_apply w)))

/-- Exchanging the first two vertices reverses the loops of maps that come from cutting the first
coordinate in two. -/
theorem swap_toLoops (m : ℕ) (Z : PointedTop.{u}) :
    simplexLoopsPerm Z (Equiv.swap 0 1) ≫ (isPrism_splitPrism m).toLoops =
      (isPrism_splitPrism m).toLoops ≫ reverseLoops (simplexLoops m Z) := by
  refine Subtype.ext (ContinuousMap.ext fun a => Path.ext (funext fun t => Subtype.ext
    (ContinuousMap.ext fun z => congrArg a.1 (stdSimplex.ext (funext fun i => ?_)))))
  have h (w : stdSimplex ℝ (Fin (m + 2))) (i) :
      simplexPerm (Equiv.swap 0 1) w i = w (Equiv.swap 0 1 i) := by
    have e := simplexPerm_apply (Equiv.swap 0 1) w (Equiv.swap 0 1 i)
    rwa [Equiv.swap_apply_self] at e
  refine (h _ i).trans ?_
  induction i using Fin.cases with
  | zero =>
    rw [Equiv.swap_apply_left, splitPrism_one, splitPrism_zero]
    rfl
  | succ j =>
    induction j using Fin.cases with
    | zero =>
      rw [Fin.succ_zero_eq_one, Equiv.swap_apply_right, splitPrism_one, splitPrism_zero]
      exact congrArg (· * z 0) (sub_sub_cancel 1 (t : ℝ)).symm
    | succ k =>
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (show k.succ.succ ≠ (1 : Fin (m + 2)) from
          fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h))]
      rfl

/-- Exchanging the first two vertices is the inverse on `πₙ S(m + 1)`, `n ≥ 1`. -/
theorem basedHomotopyMap_swap (m : ℕ) (Z : PointedTop.{u}) (n : ℕ)
    (x : HomotopyGroup (Fin (n + 1)) (simplexLoops (m + 1) Z) (simplexLoops (m + 1) Z).base) :
    basedHomotopyMap (simplexLoopsPerm Z (Equiv.swap 0 1)) (n + 1) x = x⁻¹ := by
  have h := isPrism_splitPrism m
  have hi : basedHomotopyMap (h.ofLoops (Z := Z)) (n + 1)
      (basedHomotopyMap h.toLoops (n + 1) x) = x := by
    rw [← basedHomotopyMap_comp, h.toLoops_ofLoops, basedHomotopyMap_id]
  have e : simplexLoopsPerm Z (Equiv.swap 0 1) =
      (h.toLoops ≫ reverseLoops (simplexLoops m Z)) ≫ h.ofLoops := by
    rw [← swap_toLoops, Category.assoc, h.toLoops_ofLoops, Category.comp_id]
  rw [e, basedHomotopyMap_comp, basedHomotopyMap_comp, basedHomotopyMap_reverseLoops]
  exact (map_inv (basedHomotopyHom h.ofLoops n) _).trans (congrArg _ hi)

/-- Exchanging any two vertices is the inverse on `πₙ S(m)`, `n ≥ 1`. -/
theorem basedHomotopyMap_swap_of_ne {m : ℕ} (Z : PointedTop.{u}) {a b : Fin (m + 1)} (hab : a ≠ b)
    (n : ℕ) (x : HomotopyGroup (Fin (n + 1)) (simplexLoops m Z) (simplexLoops m Z).base) :
    basedHomotopyMap (simplexLoopsPerm Z (Equiv.swap a b)) (n + 1) x = x⁻¹ := by
  obtain _ | m := m
  · exact absurd (Subsingleton.elim (α := Fin 1) a b) hab
  obtain ⟨g, rfl, rfl⟩ : ∃ g : Equiv.Perm (Fin (m + 2)), g 0 = a ∧ g 1 = b := by
    have h : Equiv.swap 0 a 1 ≠ a := fun h => Fin.zero_ne_one
      ((Equiv.swap 0 a).injective ((Equiv.swap_apply_left 0 a).trans h.symm))
    refine ⟨Equiv.swap (Equiv.swap 0 a 1) b * Equiv.swap 0 a, ?_, Equiv.swap_apply_left _ _⟩
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h.symm hab]
  have e (y) : basedHomotopyMap (simplexLoopsPerm Z g⁻¹) (n + 1)
      (basedHomotopyMap (simplexLoopsPerm Z g) (n + 1) y) = y := by
    rw [← basedHomotopyMap_comp, ← simplexLoopsPerm_mul, mul_inv_cancel, simplexLoopsPerm_one,
      basedHomotopyMap_id]
  rw [Equiv.swap_apply_apply, simplexLoopsPerm_mul, simplexLoopsPerm_mul, basedHomotopyMap_comp,
    basedHomotopyMap_comp, basedHomotopyMap_swap]
  exact (map_inv (basedHomotopyHom (simplexLoopsPerm Z g⁻¹) n) _).trans (congrArg _ (e x))

/-- A permutation of the vertices of `Δᵐ` acts on `πₙ S(m)`, `n ≥ 1`, by its sign. -/
theorem basedHomotopyMap_simplexLoopsPerm {m : ℕ} (Z : PointedTop.{u})
    (f : Equiv.Perm (Fin (m + 1))) (n : ℕ)
    (x : HomotopyGroup (Fin (n + 1)) (simplexLoops m Z) (simplexLoops m Z).base) :
    basedHomotopyMap (simplexLoopsPerm Z f) (n + 1) x = x ^ ((Equiv.Perm.sign f : ℤˣ) : ℤ) := by
  induction f using Equiv.Perm.swap_induction_on generalizing x with
  | one => rw [simplexLoopsPerm_one, basedHomotopyMap_id, map_one, Units.val_one, zpow_one]
  | swap_mul f a b hab ih =>
    rw [simplexLoopsPerm_mul, basedHomotopyMap_comp, basedHomotopyMap_swap_of_ne Z hab, ih, map_mul,
      Equiv.Perm.sign_swap hab, neg_one_mul, Units.val_neg, zpow_neg, inv_zpow]

end ComplementaryLemmas
