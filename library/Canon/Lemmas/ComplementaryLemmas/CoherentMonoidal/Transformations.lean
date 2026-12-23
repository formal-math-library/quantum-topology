import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.Composites
import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.Laws

/-!
# The laws of the tensor product for families of objects

Let `T` be a tensor product and `e` a unit object of a symmetric monoidal infinity-category with
underlying infinity-category `U`.  The homotopies of associativity, unitality and commutativity,
read at families `K ⟶ U` of objects, satisfy the pentagon, the triangle and the hexagon as natural
transformations up to homotopy: the composites on both sides have a common value.

See more: Lurie, *Higher algebra*, Remark 2.1.2.20 and Remark 2.1.3.4.

## Main results

* `ComplementaryLemmas.CoherentMonoidal.exists_pentagon`, `triangle_transformation`, `exists_hexagon`,
  `symmetry_transformation`: the laws.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory

namespace ComplementaryLemmas.CoherentMonoidal

variable {C : SymmetricMonoidalInfinityCategory.{u}} {K : SSet.{u}}
  {T : underlyingSSet C ⊗ underlyingSSet C ⟶ underlyingSSet C} (hT : C.IsTensorProduct T)
  {e : (underlyingSSet C) _⦋0⦌} (he : C.IsUnitObject e)

/-- Composites of three and of two morphisms of diagrams that agree have a common value. -/
theorem exists_composites {p₀ p₁ p₂ p₃ q : K ⟶ underlyingSSet C}
    {a b c a' b' : K ⊗ Δ[1] ⟶ underlyingSSet C} {a₀ : ι₀ ≫ a = p₀} {a₁ : ι₁ ≫ a = p₁}
    {b₀ : ι₀ ≫ b = p₁} {b₁ : ι₁ ≫ b = p₂} {c₀ : ι₀ ≫ c = p₂} {c₁ : ι₁ ≫ c = p₃}
    {a₀' : ι₀ ≫ a' = p₀} {a₁' : ι₁ ≫ a' = q} {b₀' : ι₀ ≫ b' = q} {b₁' : ι₁ ≫ b' = p₃}
    (h : diagramHom a a₀ a₁ ≫ diagramHom b b₀ b₁ ≫ diagramHom c c₀ c₁ =
      diagramHom a' a₀' a₁' ≫ diagramHom b' b₀' b₁') :
    ∃ u v : K ⊗ Δ[1] ⟶ underlyingSSet C, IsCompositeTransformation a b u ∧
      IsCompositeTransformation u c v ∧ IsCompositeTransformation a' b' v := by
  obtain ⟨u, u₀, u₁, hu⟩ := exists_diagramHom (diagramHom a a₀ a₁ ≫ diagramHom b b₀ b₁)
  obtain ⟨v, v₀, v₁, hv⟩ := exists_diagramHom (diagramHom a' a₀' a₁' ≫ diagramHom b' b₀' b₁')
  refine ⟨u, v, (diagramHom_comp_iff _ _ _ _ u₀ u₁).1 hu.symm,
    (diagramHom_comp_iff u₀ u₁ c₀ c₁ v₀ v₁).1 ?_, (diagramHom_comp_iff _ _ _ _ v₀ v₁).1 hv.symm⟩
  rw [hu, hv, Category.assoc]
  exact h

/-- **The pentagon**, for four families of objects. -/
theorem exists_pentagon (a b c d : K ⟶ underlyingSSet C) :
    ∃ u v : K ⊗ Δ[1] ⟶ underlyingSSet C,
      IsCompositeTransformation
        (lift ((lift a (lift b c) ▷ Δ[1]) ≫ (associator hT).h) (fst K Δ[1] ≫ d) ≫ T)
        ((lift a (lift (lift b c ≫ T) d) ▷ Δ[1]) ≫ (associator hT).h) u ∧
      IsCompositeTransformation u
        (lift (fst K Δ[1] ≫ a) ((lift b (lift c d) ▷ Δ[1]) ≫ (associator hT).h) ≫ T) v ∧
      IsCompositeTransformation ((lift (lift a b ≫ T) (lift c d) ▷ Δ[1]) ≫ (associator hT).h)
        ((lift a (lift b (lift c d ≫ T)) ▷ Δ[1]) ≫ (associator hT).h) v :=
  exists_composites (pentagon_assocAt hT a b c d)

/-- **The triangle**, for two families of objects. -/
theorem triangle_transformation (a b : K ⟶ underlyingSSet C) :
    IsCompositeTransformation ((lift a (lift (SSet.const e) b) ▷ Δ[1]) ≫ (associator hT).h)
      (lift (fst K Δ[1] ≫ a) ((b ▷ Δ[1]) ≫ (leftUnitor hT he).h) ≫ T)
      (lift ((a ▷ Δ[1]) ≫ (rightUnitor hT he).h) (fst K Δ[1] ≫ b) ≫ T) :=
  (diagramHom_comp_iff _ _ _ _ _ _).1 (triangle_assocAt hT he a b)

/-- **The hexagon**, for three families of objects. -/
theorem exists_hexagon (a b c : K ⟶ underlyingSSet C) :
    ∃ u v w : K ⊗ Δ[1] ⟶ underlyingSSet C,
      IsCompositeTransformation ((lift a (lift b c) ▷ Δ[1]) ≫ (associator hT).h)
        ((lift a (lift b c ≫ T) ▷ Δ[1]) ≫ (braiding hT).h) u ∧
      IsCompositeTransformation u ((lift b (lift c a) ▷ Δ[1]) ≫ (associator hT).h) w ∧
      IsCompositeTransformation
        (lift ((lift a b ▷ Δ[1]) ≫ (braiding hT).h) (fst K Δ[1] ≫ c) ≫ T)
        ((lift b (lift a c) ▷ Δ[1]) ≫ (associator hT).h) v ∧
      IsCompositeTransformation v
        (lift (fst K Δ[1] ≫ b) ((lift a c ▷ Δ[1]) ≫ (braiding hT).h) ≫ T) w := by
  have h := hexagon_braidAt hT a b c
  obtain ⟨v, v₀, v₁, hv⟩ := exists_diagramHom (diagramHom
    (lift (braidAt hT a b) (fst K Δ[1] ≫ c) ≫ T)
    (by rw [comp_lift_assoc, ι₀_braidAt, ι₀_fst_assoc])
    (by rw [comp_lift_assoc, ι₁_braidAt, ι₁_fst_assoc]) ≫
      diagramHom (assocAt hT b a c) (ι₀_assocAt hT _ _ _) (ι₁_assocAt hT _ _ _))
  rw [← Category.assoc (diagramHom (lift (braidAt hT a b) (fst K Δ[1] ≫ c) ≫ T) _ _), ← hv] at h
  obtain ⟨u, w, h₁, h₂, h₃⟩ := exists_composites h
  exact ⟨u, v, w, h₁, h₂, (diagramHom_comp_iff _ _ _ _ v₀ v₁).1 hv.symm, h₃⟩

/-- Two exchanges cancel, for two families of objects. -/
theorem symmetry_transformation (a b : K ⟶ underlyingSSet C) :
    IsCompositeTransformation ((lift a b ▷ Δ[1]) ≫ (braiding hT).h)
      ((lift b a ▷ Δ[1]) ≫ (braiding hT).h) (fst K Δ[1] ≫ lift a b ≫ T) :=
  (diagramHom_comp_iff _ _ _ _ _ _).1
    ((symmetry_braidAt hT a b).trans (diagramHom_fst (lift a b ≫ T)).symm)

end ComplementaryLemmas.CoherentMonoidal
