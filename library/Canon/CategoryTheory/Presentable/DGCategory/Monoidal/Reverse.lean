import Canon.CategoryTheory.Presentable.DGCategory.Coherence
import Canon.CategoryTheory.Presentable.DGCategory.Conventions
import Canon.CategoryTheory.Presentable.DGCategory.E2Algebra

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

namespace MonoidalData

variable {C : SSet.{u}}

/-- An inverse of the associator of `μ` to first order: a natural transformation
`a ⊗ (b ⊗ c) → (a ⊗ b) ⊗ c` with invertible components, each a composite-inverse of the
component of `α`: `α_{a,b,c}` then the inverse compose to the identity of `(a ⊗ b) ⊗ c`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §3.1.4, unnumbered.
Catalogue: rt-con-reverse-monoidal-category. -/
structure AssociatorInverse (μ : MonoidalData C) where
  /-- The inverse associator `a ⊗ (b ⊗ c) → (a ⊗ b) ⊗ c`. -/
  inv : Homotopy (C ◁ μ.tensor ≫ μ.tensor) ((α_ C C C).inv ≫ μ.tensor ▷ C ≫ μ.tensor)
  invertible : inv.ComponentwiseInvertible
  hom_inv_id (x : (C ⊗ (C ⊗ C)) _⦋0⦌) : IsComposite (μ.associator.component x).edge
    (inv.component x).edge (Edge.id (((α_ C C C).inv ≫ μ.tensor ▷ C ≫ μ.tensor).app _ x)).edge

end MonoidalData

end SSet

namespace AdditionalLemmas

open SSet

variable {C : SSet.{u}} (μ : MonoidalData C) (ι : μ.AssociatorInverse)

/-- The inverse associator of `μ`, which is the associator of the reversed multiplication. -/
noncomputable def revAssociator :
    Homotopy ((α_ C C C).inv ≫ (lift (snd C C) (fst C C) ≫ μ.tensor) ▷ C ≫
      lift (snd C C) (fst C C) ≫ μ.tensor)
        (C ◁ (lift (snd C C) (fst C C) ≫ μ.tensor) ≫ lift (snd C C) (fst C C) ≫ μ.tensor) :=
  Homotopy.precomp
    (lift (snd C (C ⊗ C) ≫ snd C C) (lift (snd C (C ⊗ C) ≫ fst C C) (fst C (C ⊗ C)))) ι.inv

/-- The right unitor of `μ`, which is the left unitor of the reversed multiplication. -/
noncomputable def revLeftUnitor :
    Homotopy (lift (const μ.unit) (𝟙 C) ≫ lift (snd C C) (fst C C) ≫ μ.tensor) (𝟙 C) where
  h := μ.rightUnitor.h
  h₀ := by
    refine μ.rightUnitor.h₀.trans ?_
    change _ = lift (const μ.unit) (𝟙 C) ≫ lift (snd C C) (fst C C) ≫ μ.tensor
    rw [comp_lift_assoc, lift_snd, lift_fst]
  h₁ := μ.rightUnitor.h₁
  rel := μ.rightUnitor.rel

/-- The left unitor of `μ`, which is the right unitor of the reversed multiplication. -/
noncomputable def revRightUnitor :
    Homotopy (lift (𝟙 C) (const μ.unit) ≫ lift (snd C C) (fst C C) ≫ μ.tensor) (𝟙 C) where
  h := μ.leftUnitor.h
  h₀ := by
    refine μ.leftUnitor.h₀.trans ?_
    change _ = lift (𝟙 C) (const μ.unit) ≫ lift (snd C C) (fst C C) ≫ μ.tensor
    rw [comp_lift_assoc, lift_snd, lift_fst]
  h₁ := μ.leftUnitor.h₁
  rel := μ.leftUnitor.rel

/-- The associator of the reversed multiplication at `(x, y, z)` is the inverse associator at
`(z, y, x)`. -/
theorem edge_component_revAssociator (x y z : C _⦋0⦌) :
    ((revAssociator μ ι).component (x, y, z)).edge = (ι.inv.component (z, y, x)).edge :=
  edge_component_of_eq (K := ι.inv) (s := lift (snd C (C ⊗ C) ≫ snd C C)
    (lift (snd C (C ⊗ C) ≫ fst C C) (fst C (C ⊗ C)))) rfl (x, y, z)

/-- The left unitor of the reversed multiplication has the components of the right unitor. -/
theorem edge_component_revLeftUnitor (x : C _⦋0⦌) :
    ((revLeftUnitor μ).component x).edge = (μ.rightUnitor.component x).edge :=
  edge_component_congr (homotopy_mk_h _ _ _ _) x

/-- The right unitor of the reversed multiplication has the components of the left unitor. -/
theorem edge_component_revRightUnitor (x : C _⦋0⦌) :
    ((revRightUnitor μ).component x).edge = (μ.leftUnitor.component x).edge :=
  edge_component_congr (homotopy_mk_h _ _ _ _) x

/-- The reversed multiplication obeys Mac Lane's rules. -/
instance isCoherent_rev [h : IsCoherent μ.associator μ.rightUnitor μ.associator μ.leftUnitor] :
    IsCoherent (revAssociator μ ι) (revRightUnitor μ) (revAssociator μ ι) (revLeftUnitor μ) := by
  have h₁ (x) : edgeClass (μ.associator.component x) ≫ edgeClass (ι.inv.component x) = 𝟙 _ := by
    obtain ⟨s, h₂, h₀, h₁⟩ := ι.hom_inv_id x
    exact (edgeClass_comp (Edge.CompStruct.mk s h₂ h₀ h₁)).trans
      (Truncated.HomotopyCategory.homMk_id _)
  have h₂ (x) : edgeClass (ι.inv.component x) ≫ edgeClass (μ.associator.component x) = 𝟙 _ := by
    obtain ⟨i⟩ := ι.invertible x
    exact comp_eq_id (h₁ x)
      ((edgeClass_comp i.homInvId).trans (Truncated.HomotopyCategory.homMk_id _))
  exact isCoherent_reverse h h₁ h₂ (edge_component_revAssociator μ ι)
    (edge_component_revRightUnitor μ) (edge_component_revLeftUnitor μ)

end AdditionalLemmas

namespace SSet

namespace MonoidalData

variable {C : SSet.{u}}

open AdditionalLemmas

/-- The monoidal ∞-category `A^rev-mult` with reversed multiplication: the same underlying
∞-category and unit, the tensor product `a₁, a₂ ↦ a₂ ⊗ a₁`, left unitor `1 ⊗' a = a ⊗ 1 → a` the
right unitor of `μ` and vice versa, and associator `c ⊗ (b ⊗ a) → (c ⊗ b) ⊗ a` the inverse of
that of `μ` at `(c, b, a)` (supplied by `ι`).
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §3.1.4, unnumbered.
Catalogue: rt-con-reverse-monoidal-category. -/
noncomputable def rev (μ : MonoidalData C) (ι : μ.AssociatorInverse) : MonoidalData C where
  tensor := lift (snd C C) (fst C C) ≫ μ.tensor
  unit := μ.unit
  associator := revAssociator μ ι
  leftUnitor := revLeftUnitor μ
  rightUnitor := revRightUnitor μ
  invertible :=
    ⟨fun x => ⟨(ι.invertible _).some.ofEq (edge_component_revAssociator μ ι _ _ _).symm⟩,
      fun x => ⟨(μ.invertible.2.2 x).some.ofEq (edge_component_revLeftUnitor μ x).symm⟩,
      fun x => ⟨(μ.invertible.2.1 x).some.ofEq (edge_component_revRightUnitor μ x).symm⟩⟩

end MonoidalData

end SSet
