import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# A free module of infinite rank is not a finitely presentable object

`ModuleCat.not_isFinitelyPresentable_finsupp_nat`: over a nontrivial ring `R`, the free module
`R^(ℕ)` on countably many generators is not finitely presentable (compact) in `ModuleCat R`, in
the sense of `CategoryTheory.IsFinitelyPresentable`: `Hom(R^(ℕ), -)` does not commute with the
colimit of the tower `R^(ℕ) → R^(ℕ) → ⋯` of left shifts. That colimit is zero, because every
finitely supported sequence is killed by a power of the shift, but no power of the shift is zero.
-/

universe u

open CategoryTheory Limits

namespace ModuleCat

variable (R : Type u) [Ring R]

/-- The left shift `(x₀, x₁, x₂, …) ↦ (x₁, x₂, …)` of finitely supported sequences. -/
noncomputable def finsuppShift : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  Finsupp.lcomapDomain Nat.succ Nat.succ_injective

/-- The `k`-th power of the left shift reads off the entry `k` places to the right. -/
theorem finsuppShift_pow_apply (k : ℕ) (x : ℕ →₀ R) (i : ℕ) :
    (finsuppShift R ^ k) x i = x (i + k) := by
  induction k generalizing x i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    change x (i + k).succ = x (i + (k + 1))
    rfl

/-- Every finitely supported sequence is killed by a power of the left shift. -/
theorem exists_finsuppShift_pow_eq_zero (x : ℕ →₀ R) : ∃ k, (finsuppShift R ^ k) x = 0 := by
  refine ⟨x.support.sup id + 1, Finsupp.ext fun i => ?_⟩
  rw [finsuppShift_pow_apply, Finsupp.zero_apply, ← Finsupp.notMem_support_iff]
  intro h
  have := Finset.le_sup (f := id) h
  simp only [id] at this
  omega

/-- No power of the left shift is zero: its `k`-th power sends `e_k` to `e_0`. -/
theorem finsuppShift_pow_ne_zero [Nontrivial R] (k : ℕ) : finsuppShift R ^ k ≠ 0 := by
  intro h
  have h1 := finsuppShift_pow_apply R k (Finsupp.single k 1) 0
  rw [h, LinearMap.zero_apply, Finsupp.zero_apply, zero_add, Finsupp.single_eq_same] at h1
  exact zero_ne_one h1

/-- The tower `X → X → X → ⋯` of left shifts of `X = R^(ℕ)`. -/
noncomputable def finsuppShiftTower : ℕ ⥤ ModuleCat.{u} R where
  obj _ := ModuleCat.of R (ℕ →₀ R)
  map {n m} _ := ModuleCat.ofHom (finsuppShift R ^ (m - n))
  map_id n := by simp; rfl
  map_comp {n m l} f g := by
    rw [← ModuleCat.ofHom_comp, ← Module.End.mul_eq_comp, ← pow_add,
      Nat.sub_add_sub_cancel (leOfHom g) (leOfHom f)]

/-- The transition map from stage `n` to stage `m` of the tower is the `(m - n)`-th power of the
left shift. -/
theorem finsuppShiftTower_map {n m : ℕ} (f : n ⟶ m) :
    (finsuppShiftTower R).map f = ModuleCat.ofHom (finsuppShift R ^ (m - n)) :=
  rfl

/-- The zero cocone on the tower of left shifts of `R^(ℕ)`. -/
noncomputable def finsuppShiftTowerCocone : Cocone (finsuppShiftTower R) where
  pt := ModuleCat.of R PUnit
  ι := { app := fun _ => 0 }

/-- The zero cocone on the tower of left shifts is a colimit cocone. -/
noncomputable def isColimitFinsuppShiftTowerCocone : IsColimit (finsuppShiftTowerCocone R) where
  desc _ := 0
  fac s n := by
    rw [comp_zero]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨k, hk⟩ := exists_finsuppShift_pow_eq_zero R x
    have h : (s.ι.app n).hom x = (s.ι.app (n + k)).hom ((finsuppShift R ^ (n + k - n)) x) :=
      (congrArg (fun g => g.hom x) (s.w (homOfLE (Nat.le_add_right n k)))).symm
    have h0 : (finsuppShift R ^ (n + k - n)) x = 0 := by rw [Nat.add_sub_cancel_left]; exact hk
    exact ((h.trans (congrArg (s.ι.app (n + k)).hom h0)).trans (map_zero _)).symm
  uniq s m _ := (isZero_of_subsingleton (ModuleCat.of R PUnit)).eq_of_src _ _

/-- The free module `R^(ℕ)` of countably infinite rank over a nontrivial ring is not a finitely
presentable object of the category of `R`-modules: `Hom(R^(ℕ), -)` does not commute with the
colimit of the tower of left shifts, which is zero although no power of the shift is. -/
theorem not_isFinitelyPresentable_finsupp_nat [Nontrivial R] :
    ¬ IsFinitelyPresentable.{0} (ModuleCat.of R (ℕ →₀ R)) := by
  intro _
  obtain ⟨k, u, v, h⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
    (isColimitFinsuppShiftTowerCocone R) (X := ModuleCat.of R (ℕ →₀ R)) (i := 0) (j := 0)
    (𝟙 _) 0 ((isZero_of_subsingleton (ModuleCat.of R PUnit)).eq_of_tgt _ _)
  refine finsuppShift_pow_ne_zero R (k - 0) (LinearMap.ext fun x => ?_)
  have h1 : (finsuppShift R ^ (k - 0)) x = (finsuppShift R ^ (k - 0)) 0 :=
    congrArg (fun g => g.hom x) h
  exact h1.trans (map_zero _)

end ModuleCat
