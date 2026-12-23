import Canon.DefectTQFT.FRS.Symmetry
import Canon.DefectTQFT.FRS.Witnesses.Disc

/-!
# Isomorphic world sheets carry the same labels

An isomorphism of world sheets keeps the labels of the insertions.  On the disc with one insertion
inside and two on the boundary this leaves the labels as they are or exchanges the two ends of the
diameter.

## Main results

* `Checks.WorldSheetLabels.labels_eq`: the labels of isomorphic discs.
-/

open CategoryTheory MonoidalCategory MonObj DefectTQFT DefectTQFT.FRS DefectTQFT.FRS.DiscWitness

universe w v u

namespace Checks.WorldSheetLabels

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- **Isomorphic discs have the same labels**: the two objects of the insertion inside agree, and
the modules and the objects of the two boundary insertions agree or are exchanged. -/
theorem labels_eq {U V U₁ V₁ : C} {φ : bulkFields k A U V} {φ₁ : bulkFields k A U₁ V₁}
    {M N M₁ N₁ : Mod C A} {W W' W₁ W₁' : C} {ψ : boundaryFields k M N W}
    {ψ' : boundaryFields k N M W'} {ψ₁ : boundaryFields k M₁ N₁ W₁}
    {ψ₁' : boundaryFields k N₁ M₁ W₁'}
    (f : WorldSheet.Iso (disc U V φ M N W W' ψ ψ') (disc U₁ V₁ φ₁ M₁ N₁ W₁ W₁' ψ₁ ψ₁')) :
    (U₁ = U ∧ V₁ = V) ∧ ((M₁ = M ∧ N₁ = N ∧ W₁ = W ∧ W₁' = W') ∨
      (M₁ = N ∧ N₁ = M ∧ W₁ = W' ∧ W₁' = W)) := by
  refine ⟨⟨f.bulkLeft_eq (), f.bulkRight_eq ()⟩, ?_⟩
  obtain ⟨e, he⟩ : ∃ e : Bool ≃ Bool, ∀ b : Bool, f.bdryEquiv b = e b := ⟨f.bdryEquiv, fun _ => rfl⟩
  have hs : ∀ b, (if e b then M₁ else N₁) = if b then M else N := fun b =>
    he b ▸ f.bdrySource_eq b
  have ht : ∀ b, (if e b then N₁ else M₁) = if b then N else M := fun b =>
    he b ▸ f.bdryTarget_eq b
  have hc : ∀ b, (if e b then W₁ else W₁') = if b then W else W' := fun b =>
    he b ▸ f.bdryColour_eq b
  have hne : e true ≠ e false := fun h => Bool.noConfusion (e.injective h)
  have hs₁ := hs true
  have ht₁ := ht true
  have hc₁ := hc true
  have hc₂ := hc false
  revert hne hs₁ ht₁ hc₁ hc₂
  generalize e true = x
  generalize e false = y
  cases x <;> cases y <;> simp +contextual

end Checks.WorldSheetLabels
