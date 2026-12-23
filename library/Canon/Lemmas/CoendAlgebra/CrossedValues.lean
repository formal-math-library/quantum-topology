import Canon.Lemmas.CoendAlgebra.CrossedCoend
import Mathlib.Data.Fintype.Perm

/-!
# Values of the coend of crossed sets for the symmetric group `S₃`

Maps out of `F ⊗ F`, for the coend `F` of crossed sets, are determined on the coend maps of the
free crossed sets.  The product of the coend of the crossed sets of `S₃` is not commutative,
and on the coend maps it is not given by the braid with the inverse braiding, nor by the braid
in which only one of the two strands crosses by the braiding.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory.CrossedRel

/-- A map out of `F ⊗ F`, for the coend `F` of crossed sets, is determined by its composites
with the coend maps of the free crossed sets. -/
theorem coend_tensor_hom_ext {G : Type} [Group G] {M : CrossedRel G}
    {f g : coend G ⊗ coend G ⟶ M}
    (h : ∀ s₁ s₂ : G, (coendι (orbit s₁) ⊗ₘ coendι (orbit s₂)) ≫ f =
      (coendι (orbit s₁) ⊗ₘ coendι (orbit s₂)) ≫ g) : f = g := by
  refine hom_ext fun p m => ?_
  obtain ⟨⟨s₁, c₁⟩, ⟨s₂, c₂⟩⟩ := p
  have h' := congrArg (fun φ => Hom.rel φ (((1, c₁), (1, c₂)) : (G × G) × (G × G)) m) (h s₁ s₂)
  simp only [eq_iff_iff] at h'
  constructor
  · intro hf
    obtain ⟨⟨q₁, q₂⟩, ⟨hq₁, hq₂⟩, hq⟩ := h'.1 ⟨(⟨s₁, c₁⟩, ⟨s₂, c₂⟩),
      ⟨(rel_coendι_orbit s₁ c₁ _).2 rfl, (rel_coendι_orbit s₂ c₂ _).2 rfl⟩, hf⟩
    obtain rfl := (rel_coendι_orbit s₁ c₁ _).1 hq₁
    obtain rfl := (rel_coendι_orbit s₂ c₂ _).1 hq₂
    exact hq
  · intro hg
    obtain ⟨⟨q₁, q₂⟩, ⟨hq₁, hq₂⟩, hq⟩ := h'.2 ⟨(⟨s₁, c₁⟩, ⟨s₂, c₂⟩),
      ⟨(rel_coendι_orbit s₁ c₁ _).2 rfl, (rel_coendι_orbit s₂ c₂ _).2 rfl⟩, hg⟩
    obtain rfl := (rel_coendι_orbit s₁ c₁ _).1 hq₁
    obtain rfl := (rel_coendι_orbit s₂ c₂ _).1 hq₂
    exact hq

/-- The product of the coend of the crossed sets of `S₃` is not commutative: the product of
`((0 1), 1)` and `((1 2), 1)` is `((0 1) (1 2), 1)`, and after the braiding it is
`((1 2) (0 1), 1)`. -/
theorem coendMul_ne_braiding_coendMul :
    (coendMul : coend (Equiv.Perm (Fin 3)) ⊗ coend (Equiv.Perm (Fin 3)) ⟶ _) ≠
      (β_ _ _).hom ≫ coendMul := by
  intro h
  have h₁ : Hom.rel (coendMul (G := Equiv.Perm (Fin 3)))
      ((⟨Equiv.swap 0 1, 1⟩, ⟨Equiv.swap 1 2, 1⟩) :
        CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3)))
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, 1⟩ :=
    (rel_coendMul _ _ _).2 (by decide)
  rw [h] at h₁
  obtain ⟨y, hy, h₂⟩ := h₁
  obtain rfl := (rel_braiding_coend _ _ _).1 hy
  exact absurd ((rel_coendMul _ _ _).1 h₂).2 (by decide +kernel)

/-- The braid in the product matters: for the free crossed sets `V` and `W` of `S₃` on points of
degrees `(0 1)` and `(1 2)`, the product of the coend maps of `V` and `W` is not the coend map
of `V ⊗ W` after the braid in which `V* ⊗ V` crosses `W*` by the inverse braiding. -/
theorem coendι_mul_ne_inverse_braid (V W : CrossedRel (Equiv.Perm (Fin 3)))
    (hV : V = orbit (Equiv.swap 0 1)) (hW : W = orbit (Equiv.swap 1 2)) :
    (coendι V ⊗ₘ coendι W) ≫ coendMul ≠
      ((α_ ((Vᘁ : CrossedRel _) ⊗ V) (Wᘁ : CrossedRel _) W).inv ≫
        (β_ (Wᘁ : CrossedRel _) ((Vᘁ : CrossedRel _) ⊗ V)).inv ▷ W ≫
        (α_ (Wᘁ : CrossedRel _) ((Vᘁ : CrossedRel _) ⊗ V) W).hom ≫
        (Wᘁ : CrossedRel _) ◁ (α_ (Vᘁ : CrossedRel _) V W).hom ≫
        (α_ (Wᘁ : CrossedRel _) (Vᘁ : CrossedRel _) (V ⊗ W)).inv) ≫
      @coendι _ _ (V ⊗ W) hasRightDualTensor := by
  subst hV hW
  intro h
  have h₁ : Hom.rel ((coendι (orbit (Equiv.swap (0 : Fin 3) 1)) ⊗ₘ
      coendι (orbit (Equiv.swap (1 : Fin 3) 2))) ≫ coendMul)
      ((((1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3))),
        ((1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3)))) :
        (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) × (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)))
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, 1⟩ :=
    ⟨(⟨Equiv.swap 0 1, 1⟩, ⟨Equiv.swap 1 2, 1⟩),
      ⟨(rel_coendι_orbit _ _ _).2 rfl, (rel_coendι_orbit _ _ _).2 rfl⟩,
      (rel_coendMul _ _ _).2 (by decide)⟩
  rw [h] at h₁
  obtain ⟨y, hy, h₂⟩ := h₁
  obtain rfl := (rel_coendBraid_inv _ _ _ _ _ _ _ _ _).1 hy
  obtain ⟨v, w, hv, hw, hb, -, -⟩ := (rel_coendι_tensor _ _ _ _ _ _ _).1 h₂
  simp only [rel_evaluation] at hv hw
  subst hv hw
  revert hb
  decide +kernel

/-- Both strands of `V* ⊗ V` must cross `W*` by the braiding: for the free crossed sets `V` and
`W` of `S₃` on points of degrees `(0 1)` and `(1 2)`, the product of the coend maps of `V` and
`W` is not the coend map of `V ⊗ W` after the braid in which `V*` crosses `W*` by the braiding
and `V` crosses it by the inverse braiding. -/
theorem coendι_mul_ne_mixed_braid (V W : CrossedRel (Equiv.Perm (Fin 3)))
    (hV : V = orbit (Equiv.swap 0 1)) (hW : W = orbit (Equiv.swap 1 2)) :
    (coendι V ⊗ₘ coendι W) ≫ coendMul ≠
      ((α_ ((Vᘁ : CrossedRel _) ⊗ V) (Wᘁ : CrossedRel _) W).inv ≫
        ((α_ (Vᘁ : CrossedRel _) V (Wᘁ : CrossedRel _)).hom ≫
          (Vᘁ : CrossedRel _) ◁ (β_ (Wᘁ : CrossedRel _) V).inv ≫
          (α_ (Vᘁ : CrossedRel _) (Wᘁ : CrossedRel _) V).inv ≫
          (β_ (Vᘁ : CrossedRel _) (Wᘁ : CrossedRel _)).hom ▷ V ≫
          (α_ (Wᘁ : CrossedRel _) (Vᘁ : CrossedRel _) V).hom) ▷ W ≫
        (α_ (Wᘁ : CrossedRel _) ((Vᘁ : CrossedRel _) ⊗ V) W).hom ≫
        (Wᘁ : CrossedRel _) ◁ (α_ (Vᘁ : CrossedRel _) V W).hom ≫
        (α_ (Wᘁ : CrossedRel _) (Vᘁ : CrossedRel _) (V ⊗ W)).inv) ≫
      @coendι _ _ (V ⊗ W) hasRightDualTensor := by
  subst hV hW
  intro h
  have h₁ : Hom.rel ((coendι (orbit (Equiv.swap (0 : Fin 3) 1)) ⊗ₘ
      coendι (orbit (Equiv.swap (1 : Fin 3) 2))) ≫ coendMul)
      ((((1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3))),
        ((1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3)))) :
        (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) × (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)))
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, 1⟩ :=
    ⟨(⟨Equiv.swap 0 1, 1⟩, ⟨Equiv.swap 1 2, 1⟩),
      ⟨(rel_coendι_orbit _ _ _).2 rfl, (rel_coendι_orbit _ _ _).2 rfl⟩,
      (rel_coendMul _ _ _).2 (by decide)⟩
  rw [h] at h₁
  obtain ⟨y, hy, h₂⟩ := h₁
  obtain rfl := (rel_coendBraid_mixed _ _ _ _ _ _ _ _ _).1 hy
  obtain ⟨v, w, hv, hw, -, hm, -⟩ := (rel_coendι_tensor _ _ _ _ _ _ _).1 h₂
  simp only [rel_evaluation] at hv hw
  subst hv hw
  revert hm
  decide +kernel

end CategoryTheory.CrossedRel
