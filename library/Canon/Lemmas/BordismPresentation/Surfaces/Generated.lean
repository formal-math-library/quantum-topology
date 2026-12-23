/-
A closed family of classes of surfaces between disjoint unions of circles contains every class.
-/
import Canon.Lemmas.BordismPresentation.Surfaces.Permutations
import Canon.Lemmas.Bordism.Generation

/-!
# Closed families contain every surface

Every surface is glued from mapping cylinders, discs, caps and pairs of pants
(`BordismB.generated`).  Read through identifications of its ends with unions of circles, its
class therefore lies in every closed family.

## Main results

* `BordismPresentation.Surfaces.IsClosedFamily.mk_mem`: the class of every bordism between the
  manifolds of
  two binary words lies in a closed family.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB

open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Surfaces

open ClosedOrientedManifold

variable {S : ∀ a b : FreeMonoidalCategory PUnit.{1}, (circles a ⟶ circles b) → Prop}

/-- The bordism `W` lies in the family `S`: at every geometric identification of its two ends
with manifolds of words, its class is in `S`. -/
def LiesIn (S : ∀ a b : FreeMonoidalCategory PUnit.{1}, (circles a ⟶ circles b) → Prop)
    {M N : ClosedOrientedManifold 1} (W : BordismB M N) : Prop :=
  ∀ (a b : FreeMonoidalCategory PUnit.{1}) (φ : circles a ≅ M) (ψ : circles b ≅ N),
    IsGeometric φ → IsGeometric ψ → S a b (φ.hom ≫ BordismB.Hom.mk W ≫ ψ.inv)

/-- One pair of geometric identifications is enough. -/
theorem IsClosedFamily.liesIn_of_mem (hS : IsClosedFamily S) {M N : ClosedOrientedManifold 1}
    {W : BordismB M N} {a b : FreeMonoidalCategory PUnit.{1}} {φ : circles a ≅ M}
    {ψ : circles b ≅ N} (hφ : IsGeometric φ) (hψ : IsGeometric ψ)
    (h : S a b (φ.hom ≫ BordismB.Hom.mk W ≫ ψ.inv)) : LiesIn S W := by
  intro a' b' φ' ψ' hφ' hψ'
  have h' := hS.comp (hS.of_isGeometric (hφ'.trans hφ.symm))
    (hS.comp h (hS.of_isGeometric (hψ.trans hψ'.symm)))
  simpa using h'

/-- A bordism between the manifolds of two words whose class is in a closed family lies in it. -/
theorem IsClosedFamily.liesIn_of_mk (hS : IsClosedFamily S) {a b : FreeMonoidalCategory PUnit.{1}}
    {W : BordismB (circles a) (circles b)} (h : S a b (BordismB.Hom.mk W)) : LiesIn S W := by
  refine hS.liesIn_of_mem (isGeometric_refl (circles a)) (isGeometric_refl (circles b)) ?_
  simpa using h

/-- Every generated bordism lies in a closed family. -/
theorem IsClosedFamily.liesIn (hS : IsClosedFamily S) {M N : ClosedOrientedManifold 1}
    {W : BordismB M N} (hW : Generated W) : LiesIn S W := by
  induction hW with
  | @equiv M N W W' e _ ih =>
    intro a b φ ψ hφ hψ
    have h := ih a b φ ψ hφ hψ
    rwa [BordismB.Hom.mk_eq_mk e] at h
  | @glue M N P W₁ W₂ X j₁ j₂ hX _ _ ih₁ ih₂ =>
    intro a b φ ψ hφ hψ
    obtain ⟨k, χ, hχ⟩ := exists_isGeometric_circlesWord N
    have h := hS.comp (ih₁ a _ φ χ hφ hχ) (ih₂ _ b χ ψ hχ hψ)
    have e : @CategoryStruct.comp (ClosedOrientedManifold 1) _ M N P (BordismB.Hom.mk W₁)
        (BordismB.Hom.mk W₂) = BordismB.Hom.mk X :=
      BordismB.Hom.mk_comp_mk_eq_of_isGluing hX
    simpa [reassoc_of% e] using h
  | @sum M N M' N' W W' _ _ ih ih' =>
    obtain ⟨a, φ, hφ⟩ := exists_isGeometric_circlesWord M
    obtain ⟨b, ψ, hψ⟩ := exists_isGeometric_circlesWord N
    obtain ⟨a', φ', hφ'⟩ := exists_isGeometric_circlesWord M'
    obtain ⟨b', ψ', hψ'⟩ := exists_isGeometric_circlesWord N'
    refine hS.liesIn_of_mem (a := (circlesWord a).tensor (circlesWord a'))
      (b := (circlesWord b).tensor (circlesWord b')) (φ := φ ⊗ᵢ φ') (ψ := ψ ⊗ᵢ ψ')
      (hφ.tensor hφ') (hψ.tensor hψ') ?_
    have h := hS.tensor (ih _ _ φ ψ hφ hψ) (ih' _ _ φ' ψ' hφ' hψ')
    have e : (φ.hom ⊗ₘ φ'.hom) ≫ (BordismB.Hom.mk W ⊗ₘ BordismB.Hom.mk W' :
        M ⊗ M' ⟶ N ⊗ N') ≫ (ψ.inv ⊗ₘ ψ'.inv) =
      (φ.hom ≫ BordismB.Hom.mk W ≫ ψ.inv) ⊗ₘ (φ'.hom ≫ BordismB.Hom.mk W' ≫ ψ'.inv) := by
      simp
    exact e ▸ h
  | @ofDiffeo M N f hf =>
    intro a b φ ψ hφ hψ
    exact hS.of_isGeometric (hφ.trans ((isGeometric_isoOfDiffeo f hf).trans hψ.symm))
  | disc => exact hS.liesIn_of_mk (a := .unit) (b := .of PUnit.unit) hS.disc
  | cap => exact hS.liesIn_of_mk (a := .of PUnit.unit) (b := .unit) hS.cap
  | pants =>
    exact hS.liesIn_of_mk
      (a := (FreeMonoidalCategory.of PUnit.unit).tensor (.of PUnit.unit))
      (b := .of PUnit.unit) hS.pants
  | copants =>
    exact hS.liesIn_of_mk (a := .of PUnit.unit)
      (b := (FreeMonoidalCategory.of PUnit.unit).tensor (.of PUnit.unit)) hS.copants

/-- **Every surface lies in a closed family**: the class of every bordism between the manifolds
of two binary words in the circle is in the family. -/
theorem IsClosedFamily.mk_mem (hS : IsClosedFamily S) {a b : FreeMonoidalCategory PUnit.{1}}
    (W : BordismB (circles a) (circles b)) : S a b (BordismB.Hom.mk W) := by
  have h := hS.liesIn (BordismB.generated W) a b (Iso.refl _) (Iso.refl _) (isGeometric_refl _)
    (isGeometric_refl _)
  simpa using h

end BordismPresentation.Surfaces
