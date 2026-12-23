/-
The values at unions of discs from points with labels in the category of colours.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.BalancedReading
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Cocone
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.CoordinateUnions
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Laws
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.DayLabels
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.JuxtapositionTransfer
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.PointsExtension

/-!
# Values at unions of discs from points

Suppose points with colours as labels give lawful values on the tame planes of the unions of
smooth discs, linear in each label and natural in the inclusions, juxtaposed inside every family
from lawful values inside one plane, and universal at a family of all the discs of each union.
Then the disk algebra of a Day convolution extension of the colours takes as values at the unions
of discs the free cocompletions of their skein categories, compatibly with the inclusions.

## Main results

* `FactorizationHomology.Bridge.isUniversal_of_representables`: universality read at
  representable labels.
* `RibbonGraphB.PointsSystem`: the assumptions on points.
* `RibbonGraphB.PointsSystem.nonempty_discReading`: the values at the unions of discs.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace Canon PrTensor
open FactorizationHomology FactorizationHomology.Bridge
open FactorizationHomology.Bridge.DiscSystem
open scoped Manifold ContDiff

attribute [local instance] Canon.PresentableLinearCategory.isLocallyPresentable
attribute [local instance] Canon.PresentableLinearCategory.Hom.linear
attribute [local instance] Canon.PresentableLinearCategory.Hom.preservesColimits

noncomputable section

namespace FactorizationHomology.Bridge

universe w

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]

/-- A functor of several labels which agrees at representables with a universal one is
universal. -/
theorem isUniversal_of_representables {n : ℕ} {E : Pr.{w, w, w+1} k}
    {G T : (Fin n → LabelModule k A) ⥤ E.carrier} (hG : labelFunctors k A n E G)
    (hT : IsUniversal (freeTests k fun _ : Fin n => A) (idTests E) T)
    (e : piMap (labelYoneda k A) n ⋙ T ≅ piMap (labelYoneda k A) n ⋙ G) :
    IsUniversal (freeTests k fun _ : Fin n => A) (idTests E) G :=
  hT.of_iso ((labelFunctors k A n E).ι.mapIso
    ((Functor.FullyFaithful.ofFullyFaithful (labelRestrict k A n E)).preimageIso
      (X := ⟨T, hT.tested (G := 𝟭 E.carrier)
        (isTested_id_iff.2 ⟨inferInstance, inferInstance, inferInstance⟩)⟩)
      (Y := ⟨G, hG⟩) e))

end FactorizationHomology.Bridge

namespace RibbonGraphB

universe w

variable (k : Type w) [CommRing k] {A : Type w} [SmallCategory A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] (θ : 𝟭 A ≅ 𝟭 A) [BalancedBraided A]
  (M : Type w) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- Points with colours as labels at the tame planes of the unions of smooth discs: lawful values
in skein categories, natural in the inclusions, juxtaposed from those inside one plane and
universal at the discs of each union. -/
structure PointsSystem where
  /-- The values. -/
  value : ∀ V : SmoothDiscs (surfaceCopy M),
    DiscSystem.Value (DiscSystem.smooth (discUnion V).1) A (SkeinCat k θ (discOpens V))
  /-- Their operations. -/
  ops : ∀ V, DiscSystem.Ops (value V)
  laws : ∀ V, (ops V).Laws
  linear : ∀ V r e, ((value V r).obj e).IsSlotwiseLinear k
  /-- The comparisons along inclusions. -/
  map : ∀ {V V' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V') (r : ℕ),
    (value V).postcomp (SkeinCat.inclusion k θ (discOpens_mono (leOfHom f))) r ≅
      (value V').pullback (DiscSystem.smoothPostMap (discArrow f)) r
  map_relabel : ∀ {V V' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V') {r : ℕ}
    (τ : Equiv.Perm (Fin r)) (e : TamePlanes (discUnion V).1 r) (X : Fin r → A),
    (((ops V).postcomp (SkeinCat.inclusion k θ
        (discOpens_mono (leOfHom f)))).relabelAt τ e X).hom ≫
        ((map f r).hom.app ⟨e⟩).app X =
      ((map f r).hom.app ⟨_⟩).app (X ∘ τ) ≫
        (((ops V').pullback (DiscSystem.smoothPostMap (discArrow f))).relabelAt τ e X).hom
  map_fuse : ∀ {V V' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V') {r : ℕ}
    (e : TamePlanes (discUnion V).1 (r + 1)) (X : Fin (r + 2) → A),
    (((ops V).postcomp (SkeinCat.inclusion k θ (discOpens_mono (leOfHom f)))).fuseAt e X).hom ≫
        ((map f (r + 1)).hom.app ⟨e⟩).app ((DiscTuple.merge A r).obj X) =
      ((map f (r + 2)).hom.app ⟨_⟩).app X ≫
        (((ops V').pullback (DiscSystem.smoothPostMap (discArrow f))).fuseAt e X).hom
  map_unit : ∀ {V V' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V') {r : ℕ}
    (e : TamePlanes (discUnion V).1 (r + 1)) (X : Fin r → A),
    (((ops V).postcomp (SkeinCat.inclusion k θ (discOpens_mono (leOfHom f)))).unitAt e X).hom ≫
        ((map f (r + 1)).hom.app ⟨e⟩).app (Fin.cons (𝟙_ A) X) =
      ((map f r).hom.app ⟨_⟩).app X ≫
        (((ops V').pullback (DiscSystem.smoothPostMap (discArrow f))).unitAt e X).hom
  map_comp : ∀ {V V' V'' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V') (g : V' ⟶ V'') (r : ℕ)
    (y : TamePlanes (discUnion V).1 r) (X : Fin r → A),
    ((map (f ≫ g) r).hom.app ⟨y⟩).app X =
      (SkeinCat.inclusionIso k θ (discOpens_mono (leOfHom f)) (discOpens_mono (leOfHom g))
          (discOpens_mono (leOfHom (f ≫ g)))).inv.app (((value V r).obj ⟨y⟩).obj X) ≫
        (SkeinCat.inclusion k θ (discOpens_mono (leOfHom g))).map
            (((map f r).hom.app ⟨y⟩).app X) ≫
          ((map g r).hom.app ⟨y.postcomp (discArrow f)⟩).app X ≫
            ((value V'').cast (postcomp_postcomp _ _ _ (discArrow_comp f g) y) rfl).hom
  /-- The category of the values inside one plane. -/
  plane : Type w
  [category : SmallCategory plane]
  [preadditive : Preadditive plane]
  [linearPlane : Linear k plane]
  /-- The values inside one plane. -/
  planeValue : DiscSystem.Value (DiscSystem.conf 1) A plane
  /-- Their operations. -/
  planeOps : DiscSystem.Ops planeValue
  planeLaws : planeOps.Laws
  planeLinear : ∀ r e, ((planeValue r).obj e).IsSlotwiseLinear k
  juxtaposition : ∀ V {n : ℕ} (y : (smoothUnionModel (discUnion V).1).system.Y n),
    ∃ J : (Fin n → plane) ⥤ SkeinCat k θ (discOpens V), J.IsSlotwiseLinear k ∧
      Nonempty (HalfPlane.Juxtaposition (ops V) planeOps y J)
  universal : ∀ V, ∃ (n : ℕ) (ι : (unionModel.obj n).1 ≅ (discUnion V).1)
    (y : TamePlanes (discUnion V).1 n), (smoothUnionModel (discUnion V).1).map n y = ι.hom ∧
      ∃ T : (Fin n → LabelModule k A) ⥤ (discFree k θ V).carrier,
        IsUniversal (freeTests k fun _ : Fin n => A) (idTests (asPr (discFree k θ V))) T ∧
          Nonempty (piMap (labelYoneda k A) n ⋙ T ≅
            (value V n).obj ⟨y⟩ ⋙ skeinYoneda k θ (discOpens V))

attribute [local instance] PointsSystem.category PointsSystem.preadditive
  PointsSystem.linearPlane

namespace PointsSystem

variable {k θ M} (P : PointsSystem k θ M)

include P in
/-- **Points with these properties generate the values of the disk algebra at unions of discs.** -/
theorem nonempty_discReading [MonoidalCategory (LabelModule k A)]
    [BraidedCategory (LabelModule k A)] [BalancedBraided (LabelModule k A)]
    [(labelYoneda k A).Braided]
    (hleft : ∀ X : LabelModule k A, Canon.IsCocontinuousLinear k (tensorLeft X))
    (hright : ∀ X : LabelModule k A, Canon.IsCocontinuousLinear k (tensorRight X))
    (htw : ∀ a, (BalancedBraided.twist ((labelYoneda k A).obj a)).hom =
      (labelYoneda k A).map (BalancedBraided.twist a).hom)
    {ϑ : 𝟭 (leftModulePr k A).carrier ≅ 𝟭 (leftModulePr k A).carrier}
    {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrTensor.PrOp.{w} k}
    (hA : IsDiskAlgebraOf 𝔸 (leftModulePr k A) ϑ)
    (hϑ : ∀ x, ϑ.hom.app x = (BalancedBraided.twist x).hom) :
    Nonempty (DiscReading θ (diskReadingLinear hA.1) M) := by
  obtain ⟨K, eB, O, hO, hone', hone⟩ := exists_isBalanced_readFunctor hA hϑ
  let Q := unionProducts hA.1 O
  have hQ := isUniversal_unionProducts hA.1 O eB hone' hone
  have hl : Q.Laws := laws_unionProducts hA.1 O hO.laws_products
  have : MonoidalPreadditive (LabelModule k A) :=
    { whiskerLeft_zero := fun {X Y Z} => have := (hleft X).additive
        (tensorLeft X).map_zero Y Z
      zero_whiskerRight := fun {X Y Z} => have := (hright X).additive
        (tensorRight X).map_zero Y Z
      whiskerLeft_add := fun {X _ _} _ _ => have := (hleft X).additive
        (tensorLeft X).map_add
      add_whiskerRight := fun {X _ _} _ _ => have := (hright X).additive
        (tensorRight X).map_add }
  have : MonoidalLinear k (LabelModule k A) :=
    { whiskerLeft_smul := fun X _ _ r f => (hleft X).linear.map_smul f r
      smul_whiskerRight := fun r _ _ f X => (hright X).linear.map_smul f r }
  have := fun X : LabelModule k A => (hleft X).preservesColimits
  let σ₀ : DiscCocone k (LabelModule k A) (LabelModule k A) HalfPlane.orientation :=
    HalfPlane.cocone (A := LabelModule k A) k
  have hcoord : ∀ n, Nonempty (DiscSystem.Comparison (HalfPlane.coordOps σ₀ n) (Q.selfOps n)
      (DiscSystem.Map.id _) (Q.mult n)) := fun n =>
    nonempty_coordComparison_unions hA.1 eB hone' O σ₀ (HalfPlane.coconeOneDiscIso k _) hone
      hO.laws_products n
  obtain ⟨value, κ, map, hval, hcomp⟩ := exists_pointsCocones P.value P.ops P.laws P.linear P.map
    hleft hright htw P.map_relabel P.map_fuse P.map_unit P.map_comp
  have transfer : ∀ V, Nonempty
      (PlaneProducts.Transfer (R := smoothUnionModel (discUnion V).1) (value V) hQ) := fun V =>
    have : (skeinYoneda k θ (discOpens V)).Additive :=
      additive_yonedaModule k (SkeinCat k θ (discOpens V))
    have : (skeinYoneda k θ (discOpens V)).Linear k :=
      linear_yonedaModule k (SkeinCat k θ (discOpens V))
    nonempty_transfer_of_juxtaposition hleft hright htw hQ hl σ₀
      (HalfPlane.coconeOneDiscIso k _) hcoord P.planeOps P.planeLaws P.planeLinear (hval V) (κ V)
      (fun y => P.juxtaposition V y)
  refine PointsData.nonempty_discReading hl
    ({ value := value, transfer := transfer, universal := fun V => ?_, map := map,
       map_comp := hcomp } : PointsData θ M hQ)
  obtain ⟨n, ι, y, hy, T, hT, ⟨e⟩⟩ := P.universal V
  exact ⟨n, ι, y, hy,
    isUniversal_of_representables (hval V n ⟨y⟩) hT (e ≪≫ ((κ V).app n).app ⟨y⟩)⟩

end PointsSystem

end RibbonGraphB

end
