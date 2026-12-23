import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.BarFinal
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtended
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagramPreservation
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyFinal

/-!
# Left extensions along maps preserving colimits of simplicial objects

The cellular maps under a map receive a final functor from the opposite of the simplex category.
So a map of diagrams preserving the colimits of simplicial objects at every object carries
sections left extended from the cellular maps to left extended ones, whether or not the target has
any colimits.

## Main results

* `SSet.IsColimitCylinder.comp_of_final`
* `Canon.NerveSection.IsLeftExtended.push`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits

universe u

namespace SSet

/-- A map preserving the colimits of the restrictions along a final functor preserves those of the
diagrams. -/
theorem IsColimitCylinder.comp_of_final {K L : Type} [SmallCategory K] [SmallCategory L]
    (Φ : K ⥤ L)
    (hΦ : ∀ l : L, Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow l Φ))))
    {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] {g : X ⟶ Y}
    (hg : ∀ d : uliftFunctor.{u, 0}.obj (nerve K) ⟶ X, PreservesColimitOf g d)
    {k : uliftFunctor.{u, 0}.obj (nerve L) ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hk : IsColimitCylinder k z) : IsColimitCylinder (k ≫ g) (g.app _ z) := by
  obtain ⟨H, e, -⟩ := hk.exists_homotopy
  have hk₁ : ι₁ ≫ k = const z := by rw [← e]; exact H.h₁
  let U := uliftFunctor.{u, 0}.map (nerveMap Φ)
  refine (IsColimitCylinder.precomp_iff (by rw [← Category.assoc, hk₁, const_comp]) U
    fun H H' ↦ coconeSpace_o.isColimitCocone_reindex_final Φ hΦ H H').1 ?_
  rw [← Category.assoc]
  exact hg _ _ _ rfl
    (hk.precomp U fun H H' ↦ coconeSpace_o.isColimitCocone_reindex_final Φ hΦ H H')

end SSet

namespace Canon.NerveSection

/-- Pushing the values of an image is pushing the values, then mapping them. -/
theorem pushforwardNerve_push {I D : Type} [SmallCategory I] [SmallCategory D] {G : D ⥤ I}
    {F F' : I ⥤ SSet.{u}} (s : NerveSection (nerveMap G) F) (φ : F ⟶ F') {c : I}
    (β : G ⟶ (Functor.const D).obj c) :
    pushforwardNerve (s.push φ) β = pushforwardNerve s β ≫ φ.app c := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨σ⟩ ↦ ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality (β.app σ.right)) m)
    (s.app σ)).symm

variable {n : ℕ} {F F' : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k : MultiSimplex n}

open MultiSimplex in
/-- A map preserving the colimits of simplicial objects carries a section left extended from the
cellular maps to a left extended one. -/
theorem IsLeftExtended.push {s : NerveSection (nerveMap (Over.forget k).op) F}
    (hs : s.IsLeftExtended (cellularOver k).ι.op) (φ : F ⟶ F')
    (hF : ∀ c, SSet.Quasicategory (F.obj c)) (hF' : ∀ c, SSet.Quasicategory (F'.obj c))
    (hφ : ∀ c (d : SSet.uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ) ⟶ F.obj c),
      SSet.PreservesColimitOf (φ.app c) d) :
    (s.push φ).IsLeftExtended (cellularOver k).ι.op := by
  intro d c h β hβ
  obtain ⟨H, hH, hcol⟩ := hs d c h β hβ
  have := hF c
  have := hF' c
  have hk : SSet.IsColimitCylinder H.h _ := ⟨_, H, rfl, hcol⟩
  have hk' := hk.comp_of_final (g := φ.app c) (activeUnder d).ι
    isWeakEquivalence_nerve_activeUnder fun d' k z hd hc ↦
      hc.comp_of_final (blockUnder d) isWeakEquivalence_nerve_blockUnder (hφ c)
  have hz : (φ.app c).app (op ⦋0⦌) ((F.map h).app _ (s.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d))) =
      (F'.map h).app (op ⦋0⦌) ((s.push φ).app (m := op ⦋0⦌) (ComposableArrows.mk₀ d)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality h) (op ⦋0⦌)) _
  rw [hz] at hk'
  have hh : H.h ≫ φ.app c = nerveCylinder _ ≫
      pushforwardNerve (G := commaProj (cellularOver k).ι.op d ⋙ (Over.forget k).op)
        ((s.push φ).pullback (nerveMap (commaProj (cellularOver k).ι.op d))) β := by
    rw [hH, Category.assoc]
    exact congrArg (nerveCylinder _ ≫ ·) (pushforwardNerve_push _ φ β).symm
  rw [hh] at hk'
  obtain ⟨H', hH', hc'⟩ := hk'.exists_homotopy
  exact ⟨H', hH', hc'⟩

end Canon.NerveSection
