/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CoendAlgebra.CrossedCharacter
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The mirrored crossing is not a half-braiding of the coend algebra

For a group `G` that is not abelian, let `F` be the coend algebra of the crossed sets of `G`.  If a
strand crossed `F` by the inverse braiding past the leg `X*` and by the braiding past the leg `X` of
every component, then a point `v` of degree `1` would pass the point `(s, c)` of `F` as `s • v`.
The product of `(s, 1)` and `(t, 1)` is `(s t, 1)`, and `v` would pass these two points as
`t • s • v`; so the product of `F` does not pass through such a half-braiding.
-/

open CategoryTheory MonoidalCategory BraidedCategory CrossedRel

namespace ComplementaryLemmas.CoendHalfBraiding

/-- If a product passes through a half-braiding, it passes through its inverse. -/
theorem mul_inv_of_mul_hom {C : Type*} [Category C] [MonoidalCategory C] {A : C}
    {b : HalfBraiding A} {m : A ⊗ A ⟶ A} {V : C}
    (h : m ▷ V ≫ (b.β V).hom = (α_ A A V).hom ≫ A ◁ (b.β V).hom ≫ (α_ A V A).inv ≫
      (b.β V).hom ▷ A ≫ (α_ V A A).hom ≫ V ◁ m) :
    V ◁ m ≫ (b.β V).inv = (α_ V A A).inv ≫ (b.β V).inv ▷ A ≫ (α_ A V A).hom ≫
      A ◁ (b.β V).inv ≫ (α_ A A V).inv ≫ m ▷ V := by
  rw [Iso.comp_inv_eq]
  simp [h]

variable {G : Type} [Group G]

/-- With the mirrored crossings, a point `v` of a crossed set of degree `1` passes the point
`(s, c)` of the coend as `s • v`. -/
theorem rel_inv_of_mirrored {b : HalfBraiding (coend G)}
    (hb : ∀ (V X : CrossedRel G) [HasRightDual X],
      V ◁ coendι X ≫ (b.β V).inv = (α_ V (Xᘁ : CrossedRel G) X).inv ≫
        (β_ (Xᘁ : CrossedRel G) V).inv ▷ X ≫ (α_ (Xᘁ : CrossedRel G) V X).hom ≫
          (Xᘁ : CrossedRel G) ◁ (β_ V X).hom ≫ (α_ (Xᘁ : CrossedRel G) X V).inv ≫ coendι X ▷ V)
    (v : G) (p : CoendPt G) (q : CoendPt G × G) :
    Hom.rel (b.β (orbit 1)).inv ((v, p) : G × CoendPt G) q ↔ (p, p.base * v) = q := by
  obtain ⟨s, c⟩ := p
  have h := congrArg (fun f => Hom.rel f ((v, (1, c)) : G × G × G) q) (hb (orbit 1) (orbit s))
  have hs : ((orbit s)ᘁ : CrossedRel G).deg (1 : G) = s⁻¹ := by
    change (1 * s * 1⁻¹)⁻¹ = s⁻¹
    group
  simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom, rel_associator_inv,
    rel_braiding_hom, rel_braiding_inv, exists_tensor, exists_eq_left', eq_iff_iff,
    rel_coendι_orbit, hs, inv_inv, mul_one, mul_inv_cancel, one_smul] at h
  constructor
  · intro hq
    obtain ⟨_, _, _, ⟨h₁, rfl⟩, _, _, _, ⟨rfl, h₂⟩, h₃, h₄⟩ := h.1 ⟨v, _, ⟨rfl, rfl⟩, hq⟩
    cases h₁
    cases h₂
    exact Prod.ext ((rel_coendι_orbit s c _).1 h₃).symm h₄
  · rintro rfl
    obtain ⟨_, _, ⟨rfl, rfl⟩, h₁⟩ := h.2
      ⟨_, _, _, ⟨rfl, rfl⟩, _, _, _, ⟨rfl, rfl⟩, (rel_coendι_orbit s c _).2 rfl, rfl⟩
    exact h₁

/-- **The mirrored crossing is wrong**: for a group with two elements that do not commute, no
half-braiding on the coend algebra of crossed sets crosses every component by the inverse braiding
past the dual and by the braiding past the object, and lets the product pass. -/
theorem not_exists_mirrored {s t : G} (hst : s * t ≠ t * s) :
    ¬ ∃ b : HalfBraiding (MomentMapModels.crossedCoend G).X,
      (∀ (V X : CrossedRel G) [HasRightDual X],
        V ◁ (MomentMapModels.crossedCoend G).ι X ≫ (b.β V).inv =
          (α_ V (Xᘁ : CrossedRel G) X).inv ≫ (β_ (Xᘁ : CrossedRel G) V).inv ▷ X ≫
            (α_ (Xᘁ : CrossedRel G) V X).hom ≫ (Xᘁ : CrossedRel G) ◁ (β_ V X).hom ≫
              (α_ (Xᘁ : CrossedRel G) X V).inv ≫ (MomentMapModels.crossedCoend G).ι X ▷ V) ∧
      ∀ V : CrossedRel G, (MomentMapModels.crossedCoend G).mul ▷ V ≫ (b.β V).hom =
        (α_ _ _ V).hom ≫ (MomentMapModels.crossedCoend G).X ◁ (b.β V).hom ≫ (α_ _ V _).inv ≫
          (b.β V).hom ▷ (MomentMapModels.crossedCoend G).X ≫ (α_ V _ _).hom ≫
            V ◁ (MomentMapModels.crossedCoend G).mul := by
  rintro ⟨b, hb, hm⟩
  change HalfBraiding (coend G) at b
  have h := congrArg (fun f => Hom.rel f ((1, (⟨s, 1⟩, ⟨t, 1⟩)) : G × CoendPt G × CoendPt G)
    ((⟨s * t, 1⟩, s * t) : CoendPt G × G))
      (mul_inv_of_mul_hom (b := b) (m := coendMul) (hm (orbit 1)))
  simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom, rel_associator_inv,
    exists_tensor, exists_eq_left', eq_iff_iff, rel_inv_of_mirrored hb, rel_coendMul] at h
  have ht : (⟨s, 1⟩ : CoendPt G).twist = 1 := by
    simp [CoendPt.twist]
  obtain ⟨_, _, _, ⟨h₁, rfl⟩, _, _, _, ⟨rfl, h₂⟩, -, h₃⟩ := h.1
    ⟨1, _, ⟨rfl, by rw [ht, mul_one], rfl⟩, by simp [CoendPt.mul, ht]⟩
  cases h₁
  cases h₂
  exact hst (by simpa using h₃.symm)

end ComplementaryLemmas.CoendHalfBraiding
