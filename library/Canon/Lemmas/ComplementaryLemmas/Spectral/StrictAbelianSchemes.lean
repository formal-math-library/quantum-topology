import Canon.AlgebraicGeometry.Group.PDivisible.AbelianScheme
import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ComplementaryLemmas.Spectral.AbelianSchemes
import Canon.Lemmas.ComplementaryLemmas.Spectral.LatticePower
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.FurtherNotions.InfinityTests.FiniteCoproducts
import Canon.Lemmas.SSet.NerveOppositeCategory

/-!
# Abelian schemes as varieties

The scheme of a commutative abelian scheme over a commutative ring `R` is a variety in the geometry
of schemes over `R`.

## Main results

* `ComplementaryLemmas.Spectral.varietyMorphisms_of_isAbelianScheme`: the scheme of every commutative
  abelian scheme is a variety.
-/

universe v u

open CategoryTheory Limits AlgebraicGeometry SSet Simplicial Opposite

noncomputable section

namespace ComplementaryLemmas.Spectral

section Nerve

/-- Composites of functors that preserve finite coproducts preserve them. -/
theorem preservesFiniteCoproducts_comp {X Y Z : SSet.{u}} {F : X ⟶ Y} {G : Y ⟶ Z}
    (hF : InfinityCat.PreservesFiniteCoproducts F) (hG : InfinityCat.PreservesFiniteCoproducts G) :
    InfinityCat.PreservesFiniteCoproducts (F ≫ G) := by
  intro K _ _ p c hc
  obtain ⟨c₁, a₁, l₁, h₁⟩ := hF K p c hc
  obtain ⟨c₂, a₂, l₂, h₂⟩ := hG K _ c₁ h₁
  rw [MapsToColimit, ← Category.assoc]
  exact ⟨c₂, by rw [a₂, a₁]; rfl, by
    rw [l₂, l₁]; simp only [Functor.map_comp, NatTrans.comp_app]; rfl, h₂⟩

variable {D D' : Type (max u v)} [Category.{v} D] [Category.{v} D']

/-- The nerve of a functor that preserves finite products preserves them. -/
theorem preservesFiniteProducts_nerveMap (G : D ⥤ D') [Limits.PreservesFiniteProducts G] :
    SSet.PreservesFiniteProducts (nerveMap G) := by
  have := JoyalHorn.quasicategory_op (S := nerve D)
  have h := (InfinityCat.preservesFiniteCoproducts_nerveMap_iff_limits G.op).2
    (preservesFiniteCoproducts_op G)
  have e : opFunctor.map (nerveMap G) =
      (nerveOppositeIso D).inv ≫ nerveMap G.op ≫ (nerveOppositeIso D').hom :=
    (Iso.eq_inv_comp _).2 rfl
  change InfinityCat.PreservesFiniteCoproducts (opFunctor.map (nerveMap G))
  rw [e]
  exact preservesFiniteCoproducts_comp
    (fun _ _ _ _ c hc => ((InfinityCat.isEquivalence_of_isIso _).mapsToColimit_iff c).2 hc)
    (preservesFiniteCoproducts_comp h
      fun _ _ _ _ c hc => ((InfinityCat.isEquivalence_of_isIso _).mapsToColimit_iff c).2 hc)

end Nerve

variable {R : CommRingCat.{u}} (G : Over (Spec R)) [GrpObj G] [IsCommMonObj G]
  (hG : varietyMorphisms G.hom)

/-- The scheme of an abelian scheme is a variety. -/
theorem varietyMorphisms_of_isAbelianScheme {S : Scheme.{u}} (A : Over S) [GrpObj A]
    [IsAbelianScheme A] : varietyMorphisms A.hom :=
  ⟨inferInstance, inferInstance, inferInstance, .of_smooth A.hom, inferInstance⟩

end ComplementaryLemmas.Spectral
