/-
Composing tensor factors in a linear category.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Composing tensor factors in a linear category

## Main definitions

* `CategoryTheory.chainComp o g`: the composite of a chain of morphisms, the identity for an
  empty chain.
* `CategoryTheory.Linear.mergeTensor`: a recipe that composes some of the entries of a family of
  morphisms gives a multilinear map into the tensor product of the resulting hom spaces.
-/

open Function TensorProduct

noncomputable section

namespace CategoryTheory

variable {C : Type*} [Category C]

/-- The composite of a chain of morphisms `o 0 ⟶ o 1 ⟶ ⋯ ⟶ o r`, the identity if `r = 0`. -/
def chainComp : ∀ {r : ℕ} (o : Fin (r + 1) → C), (∀ i : Fin r, o i.castSucc ⟶ o i.succ) →
    (o 0 ⟶ o (Fin.last r))
  | 0, o, _ => 𝟙 (o 0)
  | _ + 1, o, g => g 0 ≫ chainComp (fun i => o i.succ) fun i => g i.succ

/-- Changing one morphism of a chain changes the composite by a fixed pre- and postcomposition. -/
theorem exists_chainComp_update : ∀ {r : ℕ} (o : Fin (r + 1) → C)
    (g : ∀ i : Fin r, o i.castSucc ⟶ o i.succ) (l : Fin r),
    ∃ (a : o 0 ⟶ o l.castSucc) (b : o l.succ ⟶ o (Fin.last r)),
      ∀ v, chainComp o (update g l v) = a ≫ v ≫ b
  | 0, _, _, l => l.elim0
  | r + 1, o, g, l => by
    refine Fin.cases ?_ ?_ l
    · refine ⟨𝟙 _, chainComp (fun i => o i.succ) fun i => g i.succ, fun v => ?_⟩
      simp [chainComp, update_of_ne, Fin.succ_ne_zero]
    · intro m
      obtain ⟨a, b, h⟩ := exists_chainComp_update (fun i => o i.succ) (fun i => g i.succ) m
      refine ⟨g 0 ≫ a, b, fun v => ?_⟩
      have e : (fun i : Fin r => update g m.succ v i.succ) = update (fun i => g i.succ) m v := by
        funext i
        rcases eq_or_ne i m with rfl | hi
        · simp
        · simp [update_of_ne hi, update_of_ne (fun h => hi (Fin.succ_injective _ h))]
      simp only [chainComp, update_of_ne (Fin.succ_ne_zero m).symm]
      rw [e, h v]
      exact (Category.assoc _ _ _).symm

namespace Linear

variable (k : Type*) [CommRing k] [Preadditive C] [Linear k C] {ι ι' : Type*} {x y : ι → C}
  {x' y' : ι' → C}

/-- A recipe `g` makes the morphism at `j` out of the morphisms at the places that `π` sends to
`j`, changing one of them only pre- and postcomposing.  The multilinear map sends a family to
the tensor product of the morphisms that `g` makes of it. -/
def mergeTensor (π : ι → ι') (g : (∀ i, x i ⟶ y i) → ∀ j, x' j ⟶ y' j)
    (hloc : ∀ [DecidableEq ι] a i v, ∀ j ≠ π i, g (update a i v) j = g a j)
    (hfac : ∀ [DecidableEq ι] a i, ∃ (p : x' (π i) ⟶ x i) (q : y i ⟶ y' (π i)),
      ∀ v, g (update a i v) (π i) = p ≫ v ≫ q) :
    MultilinearMap k (fun i => x i ⟶ y i) (⨂[k] j, (x' j ⟶ y' j)) :=
  have hupd : ∀ [DecidableEq ι] [DecidableEq ι'] a i, ∃ (p : x' (π i) ⟶ x i)
      (q : y i ⟶ y' (π i)), ∀ v, g (update a i v) = update (g a) (π i) (p ≫ v ≫ q) := by
    intro _ _ a i
    obtain ⟨p, q, h⟩ := hfac a i
    refine ⟨p, q, fun v => funext fun j => ?_⟩
    rcases eq_or_ne j (π i) with rfl | hj
    · rw [update_self, h]
    · rw [update_of_ne hj, hloc a i v j hj]
  { toFun := fun a => PiTensorProduct.tprod k (g a)
    map_update_add' := fun a i v w => by
      classical
      obtain ⟨p, q, h⟩ := hupd a i
      simp [h]
    map_update_smul' := fun a i c v => by
      classical
      obtain ⟨p, q, h⟩ := hupd a i
      simp [h] }

@[simp]
theorem mergeTensor_apply (π : ι → ι') (g : (∀ i, x i ⟶ y i) → ∀ j, x' j ⟶ y' j) hloc hfac
    (a : ∀ i, x i ⟶ y i) :
    mergeTensor k π g hloc hfac a = PiTensorProduct.tprod k (g a) :=
  rfl

end Linear

end CategoryTheory
