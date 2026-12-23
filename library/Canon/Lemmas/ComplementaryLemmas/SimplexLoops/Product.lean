/-
Homotopy groups of finite products of based spaces.
-/
import Canon.Lemmas.ComplementaryLemmas.TotTower.Exact
import Mathlib.Topology.Homotopy.Product

/-!
# Homotopy groups of finite products of based spaces

An element of `πₙ(∏ Xᵢ)`, `n ≥ 1`, is the product of the elements that its components define, in any
order.

## Main definitions

* `ComplementaryLemmas.basedPi`: the product of based spaces.
* `ComplementaryLemmas.basedPiProj`, `ComplementaryLemmas.basedPiSingle`: the projections and the inclusions of
  the factors.

## Main results

* `ComplementaryLemmas.map_eq_prod`: the value of a homomorphism from `πₙ(∏ Xᵢ)` to a commutative group is
  the product of its values on the components.
-/

universe u

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas

variable {ι : Type} (X : ι → PointedTop.{u})

/-- The product of a family of based spaces. -/
def basedPi : PointedTop.{u} := ⟨∀ i, X i, fun i => (X i).base⟩

/-- The projection to a factor. -/
def basedPiProj (i : ι) : basedPi X ⟶ X i := ⟨⟨fun x => x i, continuous_apply i⟩, rfl⟩

variable {X} in
/-- The map to a product that a family of maps defines. -/
def basedPiLift {W : PointedTop.{u}} (f : ∀ i, W ⟶ X i) : W ⟶ basedPi X :=
  ⟨⟨fun w i => (f i).1 w, continuous_pi fun i => (f i).1.continuous⟩, funext fun i => (f i).2⟩

variable {X} in
/-- Two elements of a homotopy group of a product with the same components are equal. -/
theorem basedPi_ext {n : ℕ} {a b : HomotopyGroup (Fin n) (basedPi X) (basedPi X).base}
    (h : ∀ i, basedHomotopyMap (basedPiProj X i) n a = basedHomotopyMap (basedPiProj X i) n b) :
    a = b := by
  induction a using Quotient.inductionOn with
  | _ γ =>
    induction b using Quotient.inductionOn with
    | _ δ =>
      have H (i) := (Quotient.exact (h i)).some
      exact Quotient.sound ⟨ContinuousMap.HomotopyRel.pi H⟩

variable [DecidableEq ι]

/-- The inclusion of a factor. -/
def basedPiSingle (i : ι) : X i ⟶ basedPi X :=
  ⟨⟨fun x => Function.update (basedPi X).base i x, continuous_const.update i continuous_id⟩,
    Function.update_eq_self i _⟩

/-- The component of an included point in its own factor. -/
theorem basedPiSingle_self (i : ι) (x : X i) : (basedPiSingle X i).1 x i = x :=
  Function.update_self (β := fun i => X i) i x _

/-- The components of an included point in the other factors. -/
theorem basedPiSingle_of_ne {i j : ι} (h : j ≠ i) (x : X i) :
    (basedPiSingle X i).1 x j = (X j).base :=
  Function.update_of_ne (β := fun i => X i) h x _

/-- The map that keeps the components with index in `s` and makes the others trivial. -/
def basedPiMask (s : Finset ι) : basedPi X ⟶ basedPi X :=
  ⟨⟨fun x i => if i ∈ s then x i else (X i).base, continuous_pi fun i => by
      split_ifs
      exacts [continuous_apply i, continuous_const]⟩, funext fun i => ite_self _⟩

/-- The components of the map that keeps some components. -/
theorem basedHomotopyMap_mask (s : Finset ι) (n : ℕ) (i : ι)
    (a : HomotopyGroup (Fin (n + 1)) (basedPi X) (basedPi X).base) :
    basedHomotopyMap (basedPiProj X i) (n + 1) (basedHomotopyMap (basedPiMask X s) (n + 1) a) =
      if i ∈ s then basedHomotopyMap (basedPiProj X i) (n + 1) a else 1 := by
  induction a using Quotient.inductionOn with
  | _ γ =>
    split_ifs with h
    · exact congrArg Quotient.mk' (GenLoop.ext _ _ fun y => if_pos h)
    · exact congrArg Quotient.mk' (GenLoop.ext _ _ fun y => if_neg h)

/-- Keeping only one component is projecting to the factor and including it again. -/
theorem basedPiMask_singleton (i : ι) :
    basedPiMask X {i} = basedPiProj X i ≫ basedPiSingle X i := by
  refine Subtype.ext (ContinuousMap.ext fun x => funext fun j => ?_)
  by_cases h : j = i
  · subst h
    exact (if_pos (Finset.mem_singleton_self j)).trans (basedPiSingle_self X j (x j)).symm
  · exact (if_neg fun h' => h (Finset.mem_singleton.1 h')).trans
      (basedPiSingle_of_ne X h (x i)).symm

variable {X} in
/-- The value of a homomorphism from `πₙ(∏ Xᵢ)`, `n ≥ 1`, to a commutative group is the product of
its values on the components. -/
theorem map_eq_prod [Fintype ι] {G : Type*} [CommGroup G] {n : ℕ}
    (f : HomotopyGroup (Fin (n + 1)) (basedPi X) (basedPi X).base →* G)
    (a : HomotopyGroup (Fin (n + 1)) (basedPi X) (basedPi X).base) :
    f a = ∏ i, f (basedHomotopyMap (basedPiSingle X i) (n + 1)
      (basedHomotopyMap (basedPiProj X i) (n + 1) a)) := by
  have key (s : Finset ι) : f (basedHomotopyMap (basedPiMask X s) (n + 1) a) =
      ∏ i ∈ s, f (basedHomotopyMap (basedPiMask X {i}) (n + 1) a) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, ← map_one f]
      exact congrArg f (basedPi_ext fun i => (basedHomotopyMap_mask ..).trans
        (map_one (basedHomotopyHom (basedPiProj X i) n)).symm)
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, ← ih, ← map_mul]
      refine congrArg f (basedPi_ext fun j => ?_)
      refine Eq.trans ?_ (map_mul (basedHomotopyHom (basedPiProj X j) n) _ _).symm
      refine (basedHomotopyMap_mask ..).trans (Eq.trans ?_ (congrArg₂ (· * ·)
        (basedHomotopyMap_mask X {i} n j a) (basedHomotopyMap_mask X s n j a)).symm)
      by_cases h : j = i
      · subst h
        rw [if_pos (Finset.mem_insert_self j s), if_pos (Finset.mem_singleton_self j), if_neg hi,
          mul_one]
      · rw [if_neg (fun h' => h (Finset.mem_singleton.1 h')), one_mul]
        exact if_congr (Finset.mem_insert.trans (or_iff_right h)) rfl rfl
  have e : basedPiMask X Finset.univ = 𝟙 _ :=
    Subtype.ext (ContinuousMap.ext fun x => funext fun i => if_pos (Finset.mem_univ i))
  have h := key Finset.univ
  rw [e, basedHomotopyMap_id] at h
  refine h.trans (Finset.prod_congr rfl fun i _ => congrArg f ?_)
  rw [basedPiMask_singleton, basedHomotopyMap_comp]

end ComplementaryLemmas
