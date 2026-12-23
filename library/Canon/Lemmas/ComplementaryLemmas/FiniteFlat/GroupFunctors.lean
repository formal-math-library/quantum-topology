import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.Converse
import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.GroupHomomorphisms
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveGroupFunctors

/-!
# The functor of powers at `⟨1⟩`

The value of the functor of powers of `G` at `⟨1⟩` is `G`, and the map of functors of a homomorphism
is the homomorphism there.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry.Spectral ComplementaryLemmas.Spectral
open ComplementaryLemmas.NerveMonoids ComplementaryLemmas.GroupQuotients ComplementaryLemmas.NerveInclusions
open ComplementaryLemmas.NerveGroupFunctors ComplementaryLemmas.SpecialFunctor

noncomputable section

namespace ComplementaryLemmas.FiniteFlat

section General

variable {K C : Type*} [Category* K] [Category* C]

/-- An isomorphism from a value of a functor, for an equal functor. -/
def isoOfEq {F F' : K ⥤ C} (h : F = F') {k : K} {G : C} (i : F'.obj k ≅ G) : F.obj k ≅ G :=
  (eqToIso h).app k ≪≫ i

/-- A morphism with the same arrow as `b`, read through isomorphisms. -/
theorem comp_isoOfEq_hom {F₁ F₂ F₁' F₂' : K ⥤ C} {k : K} {a : F₁.obj k ⟶ F₂.obj k}
    {b : F₁'.obj k ⟶ F₂'.obj k} (h : ComposableArrows.mk₁ a = ComposableArrows.mk₁ b)
    (h₁ : F₁ = F₁') (h₂ : F₂ = F₂') {G H : C} (i : F₁'.obj k ≅ G) (j : F₂'.obj k ≅ H) {f : G ⟶ H}
    (hf : b ≫ j.hom = i.hom ≫ f) : a ≫ (isoOfEq h₂ j).hom = (isoOfEq h₁ i).hom ≫ f := by
  subst h₁ h₂
  obtain rfl : a = b := Arrow.mk_injective _ _ (ComposableArrows.arrowEquiv.symm.injective h)
  simpa [isoOfEq] using hf

variable [CartesianMonoidalCategory C] [BraidedCategory C] (G : C) {H : C} [MonObj G]
  [IsCommMonObj G] [MonObj H] [IsCommMonObj H]

/-- The first power of an object is the object. -/
def firstPower : (powers G).obj (fin 1) ≅ G :=
  productUniqueIso fun _ : Fin 1 ↦ G

variable {G}

/-- The first power of a homomorphism is the homomorphism. -/
theorem powersMap_app_comp_firstPower (f : G ⟶ H) [IsMonHom f] :
    (powersMap f).app (fin 1) ≫ (firstPower H).hom = (firstPower G).hom ≫ f :=
  Pi.map_π (fun _ : Fin 1 ↦ f) 0

end General

variable (P : Operad.EInfinityPair.{u}) (R : CommRingCat.{u})

variable {R} {G H : Over (AlgebraicGeometry.Spec R)} [GrpObj G] [IsCommMonObj G] [GrpObj H]
  [IsCommMonObj H] (hG : projectiveSpectra R G) (hH : projectiveSpectra R H) (f : G ⟶ H)
  [IsMonHom f]

end ComplementaryLemmas.FiniteFlat
