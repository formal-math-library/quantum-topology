import Canon.InfinityCat.ProjectionMap
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Lemmas.InfinityCat.Operators.ProjectionColimit
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects

/-!
# Pushforward between perfect symmetric monoidal infinity-categories

Call a symmetric monoidal infinity-category perfect if it is compactly generated with the
dualisable objects as compact ones.  A colimit-preserving symmetric monoidal functor of perfect
stable presentably symmetric monoidal infinity-categories has a right adjoint, every right
adjoint preserves small colimits, and the projection formula holds (Ben-Zvi, Francis and Nadler,
proof of Proposition 3.10).

## Main results

* `InfinityCat.IsCompactlyGenerated.exists_adjunction`
* `InfinityCat.Operators.preservesSmallColimits_of_adjunction_of_perfect`
* `InfinityCat.Operators.satisfiesProjectionFormula_of_perfect`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet
open scoped Cardinal

namespace InfinityCat

/-- A functor preserving small colimits between compactly generated infinity-categories has a
right adjoint. -/
theorem IsCompactlyGenerated.exists_adjunction {K L : SSet.QCat.{u + 1}}
    (hK : IsCompactlyGenerated.{u} K.obj) (hL : IsCompactlyGenerated.{u} L.obj) (F : K ⟶ L)
    (hF : SSet.PreservesSmallColimits.{u} F.hom) : ∃ G, Nonempty (Adjunction F G) := by
  have : Quasicategory K.obj := K.property
  have : Quasicategory L.obj := L.property
  exact exists_adjunction_of_overObjects F fun d =>
    exists_isStronglyFinal_overObjects hK.isPresentable
      (hasSmallFillers_of_locallySmall hL.2.2.1) _ ((preservesSmallColimits_iff _).1 hF) d

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {C D : SymmetricMonoidalInfinityCategory.{u + 1}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f)
  (hCgen : IsCompactlyGenerated.{u} (underlyingSSet C))
  (hCd : ∀ x : (underlying C.proj : SSet.{u + 1}) _⦋0⦌,
    SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable C.proj x)
  (hDgen : IsCompactlyGenerated.{u} (underlyingSSet D))
  (hDd : ∀ x : (underlying D.proj : SSet.{u + 1}) _⦋0⦌,
    IsDualisable D.proj x → SSet.IsCardinalCompact.{u} ℵ₀ x)
  (hCs : IsStableCategory (underlyingSSet C)) (hDs : IsStableCategory (underlyingSSet D))
  {G : underlyingQCat D ⟶ underlyingQCat C} (adj : Adjunction (underlyingFunctor hf) G)

include hCgen hCd hDgen hDd hCs hDs adj in
/-- A right adjoint of a symmetric monoidal functor of perfect stable infinity-categories
preserves small colimits. -/
theorem preservesSmallColimits_of_adjunction_of_perfect :
    SSet.PreservesSmallColimits.{u} G.hom := by
  have : Quasicategory (underlyingSSet C) := hCgen.1
  have : Quasicategory (underlyingSSet D) := hDgen.1
  obtain ⟨S, -, hS, hSdet⟩ := hCgen.exists_detectsInvertible
  obtain ⟨T, _, hT, hTdet⟩ := hDgen.exists_detectsInvertible
  exact adj.preservesSmallColimits_of_detectsInvertible hCs hDs hCgen.2.1 hDgen.2.1 hCgen.2.2.1
    hDgen.2.2.1 hS (fun s hs => hDd _ (isDualisable_map hf ((hCd s).1 (hS s hs)))) hSdet T hT
    hTdet

include hCgen hCd hDgen hDd hCs hDs in
/-- A symmetric monoidal functor of perfect stable presentably symmetric monoidal
infinity-categories satisfies the projection formula. -/
theorem satisfiesProjectionFormula_of_perfect (hCp : C.IsPresentablySymmetricMonoidal.{u})
    (hDp : D.IsPresentablySymmetricMonoidal.{u}) : SatisfiesProjectionFormula hf adj := by
  intro M N
  refine ⟨exists_isProjectionMap _ adj M N, fun P Q d hd => ?_⟩
  exact isInvertibleEdge_projectionMap_of_compactlyGenerated _ adj hCp hDp
    (preservesSmallColimits_of_adjunction_of_perfect hf hCgen hCd hDgen hDd hCs hDs adj)
    hCgen (𝟙 _) ((preservesSmallColimits_iff _).2 fun _ _ _ _ hc => hc)
    (fun s hs => (hCd s).1 hs) M N hd

end Operators

end InfinityCat
