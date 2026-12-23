/-
The action of the coend of crossed sets and the order of evaluation.
-/
import Canon.CategoryTheory.Monoidal.Module.InternalEnd
import Canon.Lemmas.CoendAlgebra.CrossedValues

/-!
# The order of evaluation in the action of the coend of crossed sets

For the crossed sets of `S₃` and the free crossed set `N` on a point of degree `1`, the map
from the coend to the internal endomorphisms of `N` under which `(s, c)` carries `n` to `s • n`
when `c` is the inverse of the degree of `s • n` does not respect the product that evaluates the
first factor first: two points `(s₁, 1)` and `(s₂, 1)` multiply to `(s₁ s₂, 1)`.
-/

open CategoryTheory MonoidalCategory MonoidalRightAction MonObj BraidedCategory

noncomputable section

namespace CategoryTheory.CrossedRel

/-- The map under which the point `(s, c)` carries `n` to `s • n` is not multiplicative for the
product of the internal endomorphisms of the right action. -/
theorem not_mul_native_objectValue [(actionLeft (CrossedRel (Equiv.Perm (Fin 3)))
      (orbit (1 : Equiv.Perm (Fin 3)))).IsLeftAdjoint]
    (r : coend (Equiv.Perm (Fin 3)) ⟶ (actionLeft (CrossedRel (Equiv.Perm (Fin 3)))
      (orbit (1 : Equiv.Perm (Fin 3)))).rightAdjoint.obj (orbit 1))
    (hr : ∀ (n n' s c : Equiv.Perm (Fin 3)),
      Hom.rel (orbit (1 : Equiv.Perm (Fin 3)) ⊴ᵣ r ≫ internalHomEv (orbit 1) (orbit 1))
          ((n, (⟨s, c⟩ : CoendPt (Equiv.Perm (Fin 3)))) :
            Equiv.Perm (Fin 3) × CoendPt (Equiv.Perm (Fin 3))) n' ↔
        n' = s • n ∧ c = ((orbit (1 : Equiv.Perm (Fin 3))).deg n')⁻¹) :
    coendMul ≫ r ≠ (r ⊗ₘ r) ≫ μ[(actionLeft (CrossedRel (Equiv.Perm (Fin 3)))
      (orbit (1 : Equiv.Perm (Fin 3)))).rightAdjoint.obj (orbit 1)] := by
  intro h
  let N : CrossedRel (Equiv.Perm (Fin 3)) := orbit 1
  let ev := internalHomEv (A := CrossedRel (Equiv.Perm (Fin 3))) N N
  let f : N ⊗ coend (Equiv.Perm (Fin 3)) ⟶ N := N ◁ r ≫ ev
  have hμ : N ◁ μ[(actionLeft (CrossedRel (Equiv.Perm (Fin 3))) N).rightAdjoint.obj N] ≫
      ev = (α_ N _ _).inv ≫ ev ▷ _ ≫ ev := by
    have h' := ((Adjunction.ofIsLeftAdjoint (actionLeft (CrossedRel (Equiv.Perm (Fin 3))) N))
      |>.homEquiv _ N).symm_apply_apply ((αᵣ N _ _).hom ≫
        internalHomEv (A := CrossedRel (Equiv.Perm (Fin 3))) N N ⊵ᵣ _ ≫ internalHomEv N N)
    simp only [Adjunction.homEquiv_counit] at h'
    exact h'
  have e : N ◁ coendMul ≫ f = (α_ N _ _).inv ≫ f ▷ _ ≫ f := by
    have h' := congrArg (fun g => N ◁ g ≫ ev) h
    simp only [whiskerLeft_comp, Category.assoc] at h'
    refine h'.trans ((congrArg (N ◁ (r ⊗ₘ r) ≫ ·) hμ).trans ?_)
    rw [MonoidalCategory.tensorHom_def r r, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hd : ∀ n : Equiv.Perm (Fin 3), (1 : Equiv.Perm (Fin 3)) = (N.deg n)⁻¹ := fun n => by
    change 1 = (n * 1 * n⁻¹)⁻¹
    group
  have hl : Hom.rel (N ◁ coendMul ≫ f)
      ((1, (⟨a, 1⟩, ⟨b, 1⟩)) : Equiv.Perm (Fin 3) ×
        CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3))) (a * b) :=
    ⟨((1, (⟨a * b, 1⟩ : CoendPt _)) : Equiv.Perm (Fin 3) × CoendPt (Equiv.Perm (Fin 3))),
      ⟨rfl, (rel_coendMul _ _ _).2 (by decide +kernel)⟩,
      (hr 1 (a * b) (a * b) 1).2 ⟨(_root_.mul_one (a * b)).symm, hd _⟩⟩
  rw [e] at hl
  obtain ⟨_, rfl, ⟨m, q⟩, ⟨h₁, hq⟩, h₂⟩ := hl
  obtain rfl : (⟨b, 1⟩ : CoendPt (Equiv.Perm (Fin 3))) = q := hq
  obtain ⟨h₁, -⟩ := (hr _ _ _ _).1 h₁
  obtain ⟨h₂, -⟩ := (hr _ _ _ _).1 h₂
  obtain rfl : m = a * 1 := h₁
  exact absurd (show (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) =
    Equiv.swap 1 2 * (Equiv.swap 0 1 * 1) from h₂) (by decide)

end CategoryTheory.CrossedRel
