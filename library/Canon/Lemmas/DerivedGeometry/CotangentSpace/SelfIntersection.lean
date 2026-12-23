import Canon.Lemmas.DerivedGeometry.CotangentSpace.FibreProductDeformations
import Canon.Lemmas.DerivedGeometry.CotangentSpace.HomotopyInvariance

/-!
# The cotangent space of a self-intersection

The loops in the deformations of a point are the deformations of the constant path, and the loops
in the maps out of a complex are the maps out of its suspension.  So the cotangent space of the
derived self-intersection of a point of a prestack is the suspension of that of the prestack.

## Main results

* `MainEquivalence.isCotangentSpace_selfIntersection`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry LanglandsSpectral
  EnrichedDGCategory
open SSet (overFibreMap)
open DerivedGeometry.CotangentSpacePoint (pointVertex isIso_deformations_proj_point)
open DerivedGeometry.Prestack (fibreProduct IsCotangentSpace)
open FurtherNotions (chainCycles)
open scoped ZeroObject

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {V : Prestack k}

/-- The constant path at a point of a prestack, as a point of its self-intersection. -/
def constantPath (z : Prestack.point k ⟶ V) (K : CommAlgCat.{u} k) :
    (fibreProduct z z).points _⦋0⦌ :=
  (pathFibreProduct.lift (𝟙 (Prestack.point k).obj) (𝟙 _) (Eq.refl (𝟙 _ ≫ z.hom))).left.app _
    (pointVertex K)

/-- **The cotangent space of a self-intersection** is the suspension. -/
theorem isCotangentSpace_selfIntersection {L L' : ChainComplex (ModuleCat.{u} K) ℤ}
    (z : Prestack.point k ⟶ V) (hL : IsCotangentSpace K V (z.hom.left.app _ (pointVertex K)) L)
    (hp : ∀ i, Projective (L'.X i)) (hb : ∃ n : ℤ, ∀ i < n, IsZero (L'.X i))
    (h : Nonempty (HomotopyEquiv ((reindexUp _ L)⟦(1 : ℤ)⟧) (reindexUp _ L'))) :
    IsCotangentSpace K (fibreProduct z z) (constantPath z K) L' := by
  let A := SimplicialObject (ModuleCat.{u} K)
  have h₀ : IsZero (0 : A) := isZero_zero A
  obtain ⟨hσ, hLp, ⟨n, hn⟩, d, hd⟩ := hL
  obtain ⟨e, he⟩ := exists_deformations_fibreProduct (K := K) (f := z) (g := z)
    (𝟙 (Prestack.point k).obj) (𝟙 _) rfl (τ := pointVertex K) rfl rfl rfl rfl rfl
  obtain ⟨L₁, ⟨a⟩, s, hs⟩ := exists_suspension_loops L
  have := isIso_hom_pointDiagram A
  have : IsIso (deformationsOver K (Prestack.point k) (pointVertex K)).hom :=
    isIso_deformations_proj_point (K := K)
  have lV := leftFibrations_deformationsOver hσ
  have lL := leftFibrations_mapsDiagram L
  have lT : SSet.leftFibrations (diagramNerve (pointDiagram A)).hom :=
    MorphismProperty.of_isIso SSet.leftHornInclusions.rlp _
  let d' : deformationsOver K V _ ⟶ mapsFromOver L := Over.homMk d hd.1
  have hd' := FurtherTheory.RelativeMapping.isWeakEquivalence_fibreMapAt
    (leftFibrations_mapsFromOver L) d' hd
  obtain ⟨f, hf⟩ := exists_fibrewiseInverse lL (leftFibrations_mapsFromOver L) (familiesMaps L)
    (isWeakEquivalence_familiesMaps L)
  obtain ⟨g, hg⟩ := exists_loops_of_equivalence lV lL h₀.isInitial
    (fun _ _ => vertex_ext_of_subsingleton (subsingleton_mapsDiagram h₀))
    (deformationsMap z.hom rfl) (diagramNerveMap (zeroFamilies (chainCycles K) L)) (d' ≫ f)
    fun b => by
      rw [pathFibreProduct.overFibreMap_comp_eq]
      exact (hd' b).comp (hf b)
  obtain ⟨s', hs'⟩ := exists_fibrewiseInverse (leftFibrations_mapsDiagram L₁)
    (pathFibreProduct.leftFibrations_hom _ _ lT lT lL) s hs
  have hX : (fibreProduct z z).proj.app _ (constantPath z K) = pointVertex K :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (pathFibreProduct.lift
      (𝟙 (Prestack.point k).obj) (𝟙 _) (Eq.refl (𝟙 _ ≫ z.hom)))) (op ⦋0⦌)) (pointVertex K)
  have h₁ : IsCotangentSpace K (fibreProduct z z) (constantPath z K) L₁ := by
    refine ⟨hX, ?_, ⟨n + 1, isZero_suspension a hn rfl⟩, (e ≫ g ≫ s' ≫ familiesMaps L₁).left,
      isEquivalenceOver_of_isWeakEquivalence_fibres (leftFibrations_deformationsOver hX)
        (leftFibrations_mapsFromOver L₁) _ fun b => isWeakEquivalence_overFibreMap_comp (he b)
          (isWeakEquivalence_overFibreMap_comp (hg b)
            (isWeakEquivalence_overFibreMap_comp (hs' b) (isWeakEquivalence_familiesMaps L₁ b)))⟩
    intro i
    have h' : Projective ((reindexUp _ L₁).X (-i)) := Projective.of_iso
      ((HomologicalComplex.eval _ _ (-i)).mapIso a).symm (hLp (-(-i + 1)))
    exact neg_neg i ▸ h'
  refine (isCotangentSpace_iff_nonempty_homotopyEquiv h₁).mpr ⟨hp, hb, ?_⟩
  obtain ⟨h⟩ := h
  exact ⟨homotopyEquivOfCochainComplex ((HomotopyEquiv.ofIso a).trans h)⟩

end MainEquivalence

end
