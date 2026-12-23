import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure
import Canon.AlgebraicTopology.Quasicategory.Operad.Envelope

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace CategoryTheory.FinPointed

/-- Concatenation `⊕ : Fin∗ × Fin∗ → Fin∗`: `⟨m⟩ ⊕ ⟨n⟩ = ⟨m + n⟩`, the points of `⟨m⟩` first,
then those of `⟨n⟩`, and `f ⊕ g` is `f` on the first block and `g` on the second.
See more: Lurie, Higher Algebra, Remark 2.2.4.6.
Catalogue: ht-con-concatenation-functor-on-the-active-morphism-subcategory. -/
def concat : FinPointed × FinPointed ⥤ FinPointed where
  obj q := of (Nat.add q.1 q.2)
  map {q r} f := ofPartial (m := Nat.add q.1 q.2) (n := Nat.add r.1 r.2) (Fin.addCases
    (fun i => (f.1.hom.toFun (some i)).map (Fin.castAdd r.2))
    (fun j => (f.2.hom.toFun (some j)).map (Fin.natAdd r.1)))
  map_id q := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
    rcases o with _ | i
    · rfl
    · refine Fin.addCases (m := q.1) (n := q.2) (fun i => ?_) (fun j => ?_) i <;>
        simp [ofPartial]))
  map_comp {q r s} f g := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
    have h₁ : g.1.hom.toFun none = none := g.1.hom.map_point
    have h₂ : g.2.hom.toFun none = none := g.2.hom.map_point
    rcases o with _ | i
    · rfl
    · refine Fin.addCases (m := q.1) (n := q.2) (fun i => ?_) (fun j => ?_) i
      · rcases hf : f.1.hom.toFun (some i) with _ | k <;> simp [ofPartial, hf, h₁]
      · rcases hf : f.2.hom.toFun (some j) with _ | k <;> simp [ofPartial, hf, h₂]))

end CategoryTheory.FinPointed

namespace SSet

/-- Concatenation on `N(Fin∗)`: the nerve of `⊕ : Fin∗ × Fin∗ → Fin∗`, on pairs of simplices.
See more: Lurie, Higher Algebra, Remark 2.2.4.6.
Catalogue: ht-con-concatenation-functor-on-the-active-morphism-subcategory. -/
def finPointedConcat : finPointedNerve.{u} ⊗ finPointedNerve.{u} ⟶ finPointedNerve.{u} where
  app _ := ↾fun x ↦ ULift.up (x.1.down.prod' x.2.down ⋙ FinPointed.concat)
  naturality _ _ _ := rfl

variable {C : SSet.{u}}

/-- A *concatenation functor* `⊕ : C^⊗_act × C^⊗_act → C^⊗_act` of `p : C^⊗ → N(Fin∗)`: a
functor lying over `⊕` on `N(Fin∗)`, with inert natural transformations `X ⊕ Y → X` over
`⟨m + n⟩ → ⟨m⟩` and `X ⊕ Y → Y` over `⟨m + n⟩ → ⟨n⟩` (`X` over `⟨m⟩`, `Y` over `⟨n⟩`), so that
`X ⊕ Y` classifies the concatenated sequence `{Xᵢ} ∪ {Yⱼ}`.
See more: Lurie, Higher Algebra, Remark 2.2.4.6.
Catalogue: ht-con-concatenation-functor-on-the-active-morphism-subcategory. -/
structure ConcatenationFunctor (p : C ⟶ finPointedNerve.{u}) where
  /-- The functor `⊕`. -/
  toFun : (activeSubcategory p : SSet.{u}) ⊗ (activeSubcategory p : SSet.{u}) ⟶
    activeSubcategory p
  over : toFun ≫ (activeSubcategory p).ι ≫ p =
    (((activeSubcategory p).ι ≫ p) ⊗ₘ ((activeSubcategory p).ι ≫ p)) ≫ finPointedConcat
  /-- The natural transformation `X ⊕ Y → X`. -/
  projLeft : ((activeSubcategory p : SSet.{u}) ⊗ (activeSubcategory p : SSet.{u})) ⊗ Δ[1] ⟶ C
  projLeft_zero : ι₀ ≫ projLeft = toFun ≫ (activeSubcategory p).ι
  projLeft_one : ι₁ ≫ projLeft = fst _ _ ≫ (activeSubcategory p).ι
  projLeft_inert : ∀ x y : (activeSubcategory p : SSet.{u}) _⦋0⦌,
    IsInertOver p (natTransComponent projLeft (x, y)) ∧ ∃ m n : ℕ,
      p.app _ ((activeSubcategory p).ι.app _ x) = finStarVertex m ∧
      p.app _ ((activeSubcategory p).ι.app _ y) = finStarVertex n ∧
      p.app _ (natTransComponent projLeft (x, y)) = finStarEdge (FinPointed.collapseLeft m n)
  /-- The natural transformation `X ⊕ Y → Y`. -/
  projRight : ((activeSubcategory p : SSet.{u}) ⊗ (activeSubcategory p : SSet.{u})) ⊗ Δ[1] ⟶ C
  projRight_zero : ι₀ ≫ projRight = toFun ≫ (activeSubcategory p).ι
  projRight_one : ι₁ ≫ projRight = snd _ _ ≫ (activeSubcategory p).ι
  projRight_inert : ∀ x y : (activeSubcategory p : SSet.{u}) _⦋0⦌,
    IsInertOver p (natTransComponent projRight (x, y)) ∧ ∃ m n : ℕ,
      p.app _ ((activeSubcategory p).ι.app _ x) = finStarVertex m ∧
      p.app _ ((activeSubcategory p).ι.app _ y) = finStarVertex n ∧
      p.app _ (natTransComponent projRight (x, y)) = finStarEdge (FinPointed.collapseRight m n)

end SSet
