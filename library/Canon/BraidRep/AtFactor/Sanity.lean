import Canon.BraidRep.AtFactor
import Canon.ReshetikhinTuraev.Invariant
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for `BraidRep.atFactor`

It is the tensor product of `M` in position `j` with identities elsewhere, it is multiplicative in
`M`, automorphisms in two positions commute, and in the category of types it changes the `j`-th
component and no other.
-/

namespace BraidRep.AtFactorTest

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The tensor product of the family that is `M` at `j` and the identity elsewhere. -/
theorem atFactor_hom_eq_tensorPowMap (M : X ≅ X) :
    ∀ (n : ℕ) (j : Fin n), (atFactor M n j).hom =
      ReshetikhinTuraev.braidClosureValue.tensorPowMap n
        (Function.update (fun _ => 𝟙 X) j M.hom)
  | 0, j => j.elim0
  | n + 1, j => by
    have hid : ∀ n : ℕ,
        ReshetikhinTuraev.braidClosureValue.tensorPowMap n (fun _ => 𝟙 X) =
          𝟙 (tensorPow X n) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        change 𝟙 X ⊗ₘ ReshetikhinTuraev.braidClosureValue.tensorPowMap n (fun _ => 𝟙 X) = _
        rw [ih, id_tensorHom_id]; rfl
    induction j using Fin.cases with
    | zero =>
      change M.hom ▷ tensorPow X n =
        Function.update (fun _ => 𝟙 X) (0 : Fin (n + 1)) M.hom 0 ⊗ₘ
          ReshetikhinTuraev.braidClosureValue.tensorPowMap n fun i =>
            Function.update (fun _ => 𝟙 X) (0 : Fin (n + 1)) M.hom i.succ
      have h : (fun i : Fin n => Function.update (fun _ => 𝟙 X) (0 : Fin (n + 1)) M.hom i.succ) =
          fun _ => 𝟙 X := funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _
      rw [h, hid, Function.update_self, tensorHom_id]
    | succ j =>
      change X ◁ (atFactor M n j).hom =
        Function.update (fun _ => 𝟙 X) j.succ M.hom 0 ⊗ₘ
          ReshetikhinTuraev.braidClosureValue.tensorPowMap n fun i =>
            Function.update (fun _ => 𝟙 X) j.succ M.hom i.succ
      have h : (fun i : Fin n => Function.update (fun _ => 𝟙 X) j.succ M.hom i.succ) =
          Function.update (fun _ => 𝟙 X) j M.hom := by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · rw [Function.update_of_ne hi, Function.update_of_ne (by simpa using hi)]
      rw [h, ← atFactor_hom_eq_tensorPowMap M n j,
        Function.update_of_ne (Fin.succ_ne_zero j).symm, id_tensorHom]

/-- It is multiplicative in `M`, and the inverse of `M` gives the inverse. -/
theorem atFactor_trans (M N : X ≅ X) : ∀ (n : ℕ) (j : Fin n),
    atFactor (M ≪≫ N) n j = atFactor M n j ≪≫ atFactor N n j
  | 0, j => j.elim0
  | n + 1, j => by
    induction j using Fin.cases with
    | zero =>
      ext
      change (M.hom ≫ N.hom) ▷ tensorPow X n = M.hom ▷ tensorPow X n ≫ N.hom ▷ tensorPow X n
      rw [comp_whiskerRight]
    | succ j =>
      ext
      change X ◁ (atFactor (M ≪≫ N) n j).hom =
        X ◁ (atFactor M n j).hom ≫ X ◁ (atFactor N n j).hom
      rw [atFactor_trans M N n j, Iso.trans_hom, MonoidalCategory.whiskerLeft_comp]

/-- The identity of `X` gives the identity in every position. -/
theorem atFactor_refl : ∀ (n : ℕ) (j : Fin n), atFactor (Iso.refl X) n j = Iso.refl _
  | 0, j => j.elim0
  | n + 1, j => by
    induction j using Fin.cases with
    | zero => ext; simp [atFactor, tensorPow]
    | succ j => ext; simp [atFactor, atFactor_refl n j, tensorPow]

/-- Automorphisms in the first and in a later position commute. -/
theorem atFactor_zero_comm (M N : X ≅ X) (n : ℕ) (j : Fin n) :
    (atFactor M (n + 1) 0).hom ≫ (atFactor N (n + 1) j.succ).hom =
      (atFactor N (n + 1) j.succ).hom ≫ (atFactor M (n + 1) 0).hom :=
  (whisker_exchange M.hom (atFactor N n j).hom).symm

/-- The three-cycle of three points. -/
def cycle : Fin 3 ≅ Fin 3 := (finRotate 3).toIso

/-- In the category of types, position `0` of three is the first component. -/
theorem atFactor_type_zero (p q r : Fin 3) :
    (atFactor cycle 3 0).hom (p, (q, (r, PUnit.unit))) = (finRotate 3 p, (q, (r, PUnit.unit))) :=
  rfl

/-- In the category of types, position `2` of three is the third component. -/
theorem atFactor_type_two (p q r : Fin 3) :
    (atFactor cycle 3 2).hom (p, (q, (r, PUnit.unit))) = (p, (q, (finRotate 3 r, PUnit.unit))) :=
  rfl

/-- In different positions the automorphisms differ. -/
theorem atFactor_type_ne : atFactor cycle 3 0 ≠ atFactor cycle 3 2 := by
  intro h
  have h0 := atFactor_type_zero 0 0 0
  rw [h, atFactor_type_two] at h0
  exact absurd (congrArg Prod.fst h0) (by decide)

end BraidRep.AtFactorTest
