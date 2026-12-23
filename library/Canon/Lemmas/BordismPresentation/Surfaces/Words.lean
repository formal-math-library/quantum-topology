/-
Binary words in the circle as closed oriented one-manifolds, and families of classes of surfaces
between them that are closed under composition and disjoint union.
-/
import Canon.Bordism.BordismBicat
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.Lemmas.Bordism.CircleMorphisms

/-!
# Disjoint unions of circles named by binary words

## Main definitions

* `BordismPresentation.Surfaces.circles w`: the disjoint union of circles that a binary word names.
* `BordismPresentation.Surfaces.circlesWord k`: the word `A ⊗ (A ⊗ (⋯ ⊗ 1))` with `k` letters.
* `BordismPresentation.Surfaces.IsClosedFamily S`: a family of classes of bordisms between these
  manifolds
  that contains the structure isomorphisms and the four elementary surfaces and is closed under
  composition and disjoint union.

## Main results

* `BordismPresentation.Surfaces.exists_isGeometric_circlesWord`: every closed oriented
  one-manifold is
  diffeomorphic to the value of a word `circlesWord k`.
* `BordismPresentation.Surfaces.IsClosedFamily.exists_normalForm`: the value of every word is
  identified
  with that of some `circlesWord k` by classes in the family.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB

open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Surfaces

open ClosedOrientedManifold

/-- The closed one-manifold named by a binary word in the circle: its value in the bordism
bicategory, the generating object being the circle. -/
abbrev circles (w : FreeMonoidalCategory PUnit.{1}) : ClosedOrientedManifold 1 :=
  (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) w

/-- The word `A ⊗ (A ⊗ (⋯ ⊗ 1))` with `k` letters. -/
def circlesWord : ℕ → FreeMonoidalCategory PUnit.{1}
  | 0 => .unit
  | k + 1 => (FreeMonoidalCategory.of PUnit.unit).tensor (circlesWord k)

/-- A family `S` of classes of surfaces between the manifolds of binary words is closed: it
contains the identities, the associativity and unit isomorphisms with their inverses, the
symmetry, and the classes of the pair of pants, the reversed pair of pants, the disc and the cap,
and it is closed under composition and disjoint union. -/
structure IsClosedFamily
    (S : ∀ a b : FreeMonoidalCategory PUnit.{1}, (circles a ⟶ circles b) → Prop) : Prop where
  id : ∀ a : FreeMonoidalCategory PUnit.{1}, S a a (𝟙 (circles a))
  comp : ∀ {a b c} {f : circles a ⟶ circles b} {g : circles b ⟶ circles c},
    S a b f → S b c g → S a c (f ≫ g)
  tensor : ∀ {a b a' b'} {f : circles a ⟶ circles b} {g : circles a' ⟶ circles b'},
    S a b f → S a' b' g → S (a.tensor a') (b.tensor b') (f ⊗ₘ g)
  assoc : ∀ a b c : FreeMonoidalCategory PUnit.{1},
    S ((a.tensor b).tensor c) (a.tensor (b.tensor c))
    (α_ (circles a) (circles b) (circles c)).hom
  assocInv : ∀ a b c : FreeMonoidalCategory PUnit.{1},
    S (a.tensor (b.tensor c)) ((a.tensor b).tensor c)
    (α_ (circles a) (circles b) (circles c)).inv
  leftUnitor : ∀ a : FreeMonoidalCategory PUnit.{1}, S (.tensor .unit a) a (λ_ (circles a)).hom
  leftUnitorInv : ∀ a : FreeMonoidalCategory PUnit.{1}, S a (.tensor .unit a) (λ_ (circles a)).inv
  rightUnitor : ∀ a : FreeMonoidalCategory PUnit.{1}, S (a.tensor .unit) a (ρ_ (circles a)).hom
  rightUnitorInv : ∀ a : FreeMonoidalCategory PUnit.{1}, S a (a.tensor .unit) (ρ_ (circles a)).inv
  braiding : ∀ a b : FreeMonoidalCategory PUnit.{1},
    S (a.tensor b) (b.tensor a) (β_ (circles a) (circles b)).hom
  pants : S ((FreeMonoidalCategory.of PUnit.unit).tensor (.of PUnit.unit)) (.of PUnit.unit)
    (BordismB.Hom.mk BordismB.pants)
  copants : S (.of PUnit.unit) ((FreeMonoidalCategory.of PUnit.unit).tensor (.of PUnit.unit))
    (BordismB.Hom.mk BordismB.copants)
  disc : S .unit (.of PUnit.unit) (BordismB.Hom.mk BordismB.disc)
  cap : S (.of PUnit.unit) .unit (BordismB.Hom.mk BordismB.cap)

/-- Every closed oriented one-manifold is diffeomorphic, orientations preserved, to the manifold
of a word `circlesWord k`. -/
theorem exists_isGeometric_circlesWord (M : ClosedOrientedManifold 1) :
    ∃ (k : ℕ) (φ : circles (circlesWord k) ≅ M), IsGeometric φ := by
  have : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  refine induction_on_circles
    (P := fun M => ∃ (k : ℕ) (φ : circles (circlesWord k) ≅ M), IsGeometric φ) circle ?_ ?_ ?_ M
  · rintro M N ψ hψ ⟨k, φ, hφ⟩
    exact ⟨k, φ ≪≫ isoOfDiffeo ψ hψ, hφ.trans (isGeometric_isoOfDiffeo ψ hψ)⟩
  · exact ⟨0, Iso.refl _, isGeometric_refl _⟩
  · rintro N ⟨k, φ, hφ⟩
    exact ⟨k + 1, whiskerLeftIso circle φ, hφ.whiskerLeft circle⟩

/-- The manifolds of `circlesWord k` and `circlesWord l`, side by side, are identified
geometrically with that of `circlesWord (k + l)` by classes in a closed family. -/
theorem IsClosedFamily.exists_append
    {S : ∀ a b : FreeMonoidalCategory PUnit.{1}, (circles a ⟶ circles b) → Prop}
    (hS : IsClosedFamily S) : ∀ k l : ℕ,
    ∃ φ : circles ((circlesWord k).tensor (circlesWord l)) ≅ circles (circlesWord (k + l)),
      IsGeometric φ ∧ S _ _ φ.hom ∧ S _ _ φ.inv
  | 0, l => by
    rw [Nat.zero_add]
    exact ⟨λ_ (circles (circlesWord l)), isGeometric_leftUnitor _, hS.leftUnitor _,
      hS.leftUnitorInv _⟩
  | k + 1, l => by
    obtain ⟨φ, hφ, hhom, hinv⟩ := hS.exists_append k l
    rw [Nat.succ_add]
    refine ⟨α_ circle (circles (circlesWord k)) (circles (circlesWord l)) ≪≫
      (Iso.refl circle ⊗ᵢ φ), (isGeometric_associator _ _ _).trans
        ((isGeometric_refl circle).tensor hφ), ?_, ?_⟩
    · exact hS.comp (hS.assoc (.of PUnit.unit) _ _) (hS.tensor (hS.id (.of PUnit.unit)) hhom)
    · exact hS.comp (hS.tensor (hS.id (.of PUnit.unit)) hinv) (hS.assocInv (.of PUnit.unit) _ _)

/-- The manifold of every word is identified geometrically with that of some `circlesWord k` by
classes in a closed family. -/
theorem IsClosedFamily.exists_normalForm
    {S : ∀ a b : FreeMonoidalCategory PUnit.{1}, (circles a ⟶ circles b) → Prop}
    (hS : IsClosedFamily S) : ∀ a : FreeMonoidalCategory PUnit.{1},
    ∃ (k : ℕ) (φ : circles a ≅ circles (circlesWord k)),
      IsGeometric φ ∧ S _ _ φ.hom ∧ S _ _ φ.inv
  | .of PUnit.unit => ⟨1, (ρ_ circle).symm, (isGeometric_rightUnitor _).symm,
      hS.rightUnitorInv (.of PUnit.unit), hS.rightUnitor (.of PUnit.unit)⟩
  | .unit => ⟨0, Iso.refl _, isGeometric_refl _, hS.id .unit, hS.id .unit⟩
  | .tensor a b => by
    obtain ⟨k, φ, hφ, h₁, h₂⟩ := hS.exists_normalForm a
    obtain ⟨l, ψ, hψ, h₃, h₄⟩ := hS.exists_normalForm b
    obtain ⟨χ, hχ, h₅, h₆⟩ := hS.exists_append k l
    exact ⟨k + l, (φ ⊗ᵢ ψ) ≪≫ χ, (hφ.tensor hψ).trans hχ, hS.comp (hS.tensor h₁ h₃) h₅,
      hS.comp h₆ (hS.tensor h₂ h₄)⟩

end BordismPresentation.Surfaces
