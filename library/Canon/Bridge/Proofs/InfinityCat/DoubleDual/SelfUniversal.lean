import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointFamilies
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Representing
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# A corepresentable functor is universal for itself

Let `G` be a pointwise left extension of an object `e` from a vertex `x` of `X`, with unit
`η : e ⟶ G x`.  If in `E` the adjoint of a colimit cocone of a constant diagram at `e` is a weak
equivalence onto the mapping space, then the arrows out of `x` are sent by `G` and `η` onto the
arrows out of `e`: the edge `η` is a universal arrow for `G` itself.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.1.

## Main results

* `InfinityCat.isUniversalArrow_inclBase_comp`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage)
open SSet.mapCollage (IsSource inclSource inclBase proj toBase toSlice)
open InfinityCat.KanExtensions (IsExtendedAt sliceCylinder)

universe u

noncomputable section

namespace InfinityCat

open MapSpace

variable {X E : SSet.{u}} [SSet.Quasicategory X] [SSet.Quasicategory E]

/-- The unit of a pointwise left extension from a vertex is a universal arrow for the extension,
when adjoints of colimit cocones of constant diagrams at the value are weak equivalences. -/
theorem isUniversalArrow_inclBase_comp (x : X _⦋0⦌) {e : E _⦋0⦌}
    {G : mapCollage (SSet.const x : Δ[0] ⟶ X) ⟶ E} (hG : inclSource _ ≫ G = SSet.const e)
    (hext : ∀ d, IsExtendedAt (IsSource _) G ((inclBase _).app _ d))
    {η : SSet.Edge e ((inclBase _ ≫ G).app _ x)}
    (hη : η.edge = SSet.yonedaEquiv
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        inclSource _ ▷ Δ[1] ≫ toBase _ ≫ G))
    (hconv : ∀ (d : X _⦋0⦌) (y : E _⦋0⦌) (θ : SSet.mapSpace X x d ⟶ SSet.mapSpace E e y),
      IsColimitCocone (family θ) y → Canon.IsWeakEquivalence θ) :
    IsUniversalArrow (inclBase _ ≫ G) η := by
  intro d
  let g := inclBase (SSet.const x : Δ[0] ⟶ X) ≫ G
  obtain ⟨φ, hφ⟩ := exists_isComparisonMap η d
  refine ⟨φ, hφ, ?_⟩
  obtain ⟨π, hπ, k₀, k₁, hk⟩ := exists_cls_sliceCylinder_eq x d hG hη
  -- the cylinder over the slice is, up to homotopy, the family of the composite
  have htri : MapEdge.cls _ k₀ k₁ = MapSpace.cls (π ≫ φ) := hk.trans (hφ.cls_comp π)
  have hcol : SSet.IsColimitCylinder
      (toSlice (SSet.const x : Δ[0] ⟶ X) d ▷ Δ[1] ≫
        sliceCylinder (IsSource _) ((inclBase _).app _ d) ≫ G) (g.app _ d) :=
    Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso _ (hext d)
  have hfam : IsColimitCocone (family (π ≫ φ)) (g.app _ d) := by
    refine IsColimitCocone.of_cls_comp_constCls_eq (isColimitCocone_iff_isColimitCylinder.2 hcol)
      k₀ k₁ (ι₀_family _) (ι₁_family _) (SSet.Edge.id _) (isInvertibleEdge_id _) ?_
    rw [constCls_id, Category.comp_id]
    exact htri
  have : SSet.KanComplex (SSet.mapSpace X x d) := SSet.kanComplex_homSpace_of_quasicategory _ _
  have : SSet.KanComplex (SSet.mapSpace E e (g.app _ d)) :=
    SSet.kanComplex_homSpace_of_quasicategory _ _
  have hφc : IsColimitCocone (family φ) (g.app _ d) := by
    rw [isColimitCocone_iff_isColimitCylinder]
    rw [isColimitCocone_iff_isColimitCylinder, family_comp] at hfam
    exact ((isCofinal_of_isWeakEquivalence hπ).isColimitCylinder_precomp_iff
      (ι₁_family φ)).1 hfam
  exact Export.isHomotopyEquivalence_of_isWeakEquivalence (hconv d _ φ hφc)

end InfinityCat
