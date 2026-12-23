import Canon.Lemmas.AlgebraicGeometry.SchemePointsHom

/-!
# Pullbacks of schemes on points in algebras

A square of schemes over `k` that is a pullback on the points with values in all `k`-algebras is a
pullback.

## Main results

* `AlgebraicGeometry.Scheme.isPullback_of_existsUnique`
-/

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

variable {k : CommRingCat.{u}} {W X Y Z : Over (Spec k)} {fst : W ⟶ X} {snd : W ⟶ Y} {f : X ⟶ Z}
  {g : Y ⟶ Z}

/-- **Squares of schemes that are pullbacks on points in algebras are pullbacks.** -/
theorem isPullback_of_existsUnique (w : fst ≫ f = snd ≫ g)
    (h : ∀ (R : CommAlgCat.{u} k) (x : (algSpec k).obj (op R) ⟶ X)
      (y : (algSpec k).obj (op R) ⟶ Y), x ≫ f = y ≫ g → ∃! t, t ≫ fst = x ∧ t ≫ snd = y) :
    IsPullback fst snd f g := by
  have key (s : PullbackCone f g) : ∃ l : s.pt ⟶ W, l ≫ fst = s.fst ∧ l ≫ snd = s.snd := by
    choose t ht huniq using fun (R : CommAlgCat.{u} k) (x : (algSpec k).obj (op R) ⟶ s.pt) ↦
      h R (x ≫ s.fst) (x ≫ s.snd) (by rw [Category.assoc, s.condition, Category.assoc])
    obtain ⟨l, hl⟩ := exists_hom_schemePoints (Z := s.pt) (Z' := W)
      { app R := ↾(t R)
        naturality R S φ := by
          ext x
          refine (huniq S _ _ ⟨?_, ?_⟩).symm
          · exact (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (ht R x).1).trans (Category.assoc _ _ _).symm)
          · exact (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (ht R x).2).trans (Category.assoc _ _ _).symm) }
    have hl' (R : CommAlgCat.{u} k) (x : (algSpec k).obj (op R) ⟶ s.pt) : x ≫ l = t R x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hl R) x
    exact ⟨l, schemePoints_hom_ext fun R x ↦ by rw [← Category.assoc, hl', (ht R x).1],
      schemePoints_hom_ext fun R x ↦ by rw [← Category.assoc, hl', (ht R x).2]⟩
  choose l hl hl' using key
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w l hl hl' fun s m h₁ h₂ ↦ ?_⟩⟩
  refine schemePoints_hom_ext fun R x ↦ (h R (x ≫ s.fst) (x ≫ s.snd) (by
    rw [Category.assoc, s.condition, Category.assoc])).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [Category.assoc, h₁]
  · rw [Category.assoc, h₂]
  · rw [Category.assoc, hl]
  · rw [Category.assoc, hl']

end AlgebraicGeometry.Scheme
