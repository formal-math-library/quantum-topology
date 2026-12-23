import Canon.Bridge.Proofs.DerivedGeometry.PerfectSheafDualisable
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelSystems
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.TwistPerfect
import Canon.Lemmas.DerivedGeometry.SupportConditions.TwistMembership
import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.InfinityCat.Operators.ColourVertices
import Mathlib.Order.ULift

/-!
# The sheaves of systems of coherent modules along the levels of an atlas

Let models of a diagram of smooth algebras on nonempty finite sets lie, through a homotopy, over
the algebras of levels with descent.  A system of cartesian modules with finitely presented values
over the nerve of the diagram gives systems along the injections, the modules over the algebras of
the points, and functorially perfect sheaves with these modules as values.  These are the sheaves
by whose duals supported coherent sheaves are twisted.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.exists_twistSystems`: the systems, their sheaves and perfectness.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat InfinityCat.Operators
open DerivedGeometry.tuplePower (InjectiveIndex SmallIndex injectiveMaps)
open DerivedGeometry.SupportConditions (NerveModule levelNerve levelSet levelSystems)
open DerivedGeometry.SupportConditions.NerveModule (eval IsCartesian)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- **The sheaves of a system of coherent modules over the nerve of smooth levels**: the modules
over the algebras of the points, the sheaves with their values, and, as colours, perfect ones. -/
theorem exists_twistSystems [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (L : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ (dgPoints Y : SSet.{u + 1}))
    (hd : MarkedPair.Descends (moduleFamilyProj k)
      (MarkedPair.baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) L)
    {r : SmallIndex.{u} ⥤ CommAlgCat.{u} k} (hsm : ∀ S, Algebra.Smooth k (r.obj S))
    {F : InjectiveIndex.{u} ⥤ SemifreeAlgebraMaps k}
    (π : F ⋙ inducedFunctor _ ⟶
      (wideSubcategoryInclusion injectiveMaps.{u} ⋙ r) ⋙ degreeZeroAlgebras k)
    (hπ : ∀ s, IsHomologyBijective (π.app s))
    (hflat : ∀ {a b : InjectiveIndex.{u}} (θ : a ⟶ b), CommDGAlgCat.IsFlatMap (F.map θ).hom)
    (H : nerve InjectiveIndex.{u} ⊗ Δ[1] ⟶ DGAlgebra k)
    (h₀ : ι₀ ≫ H = CoherentNerve.nerveToCoherent (F ⋙ algebraConstantForms k))
    (h₁ : ι₁ ≫ H = L ≫ dgPoints.algebra Y)
    {ι : Type u} [Preorder ι] (V : ι ⥤ NerveModule (levelNerve (AsSmall.up ⋙ r)))
    (hV : ∀ a, IsCartesian (V.obj a))
    (hfp : ∀ a (S : FintypeCat.{0}), S → Module.FinitePresentation
      ((levelNerve (AsSmall.up ⋙ r)).obj S) ((eval _ S).obj (V.obj a))) :
    let down : ULift.{u + 1} ι ⥤ ι :=
      (show Monotone (ULift.down : ULift.{u + 1} ι → ι) from fun _ _ h => h).functor
    let up : ι ⥤ ULift.{u + 1} ι :=
      (show Monotone (ULift.up : ι → ULift.{u + 1} ι) from fun _ _ h => h).functor
    let W := levelSystems (down ⋙ V) fun a => hV a.down
    ∃ (G : nerve (IndexedModule (wideSubcategoryInclusion injectiveMaps.{u} ⋙ r)) ⊗ Δ[1] ⟶
        moduleFamily k)
      (D : nerve (ULift.{u + 1} ι) ⟶ (QCoh Y : SSet.{u + 1}))
      (Φ : nerve InjectiveIndex.{u} ⊗ (nerve (ULift.{u + 1} ι) ⊗ Δ[1]) ⟶ moduleFamily k),
      G ≫ moduleFamilyProj k =
        lift (nerveMap (IndexedModule.proj _) ▷ Δ[1] ≫ H) (SSet.const (NFin.pt.{u + 1} 1)) ∧
      ι₀ ≫ G = DGModulePair.sectionMap (IndexedModule.toPair π) ∧
      (∀ x, IsCoCartesianEdge (moduleFamilyProj k)
        (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G))) ∧
      Φ ≫ moduleFamilyProj k =
        fst _ _ ≫ lift (L ≫ dgPoints.algebra Y) (SSet.const (NFin.pt.{u + 1} 1)) ∧
      nerve InjectiveIndex.{u} ◁ ι₀ ≫ Φ =
        L ▷ nerve (ULift.{u + 1} ι) ≫ (dgPoints Y : SSet.{u + 1}) ◁ D ≫
          MarkedPair.sectionFamily (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})
            (NFin.pt.{u + 1} 1) ∧
      nerve InjectiveIndex.{u} ◁ ι₁ ≫ Φ = (nerveProdIso InjectiveIndex.{u} (ULift.{u + 1} ι)).inv ≫
        nerveMap (BaseChangeSystem.familySection W) ≫ ι₁ ≫ G ∧
      (∀ (d : (nerve InjectiveIndex.{u}) _⦋0⦌) (a : (nerve (ULift.{u + 1} ι)) _⦋0⦌),
        IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv
          (lift (SSet.const d) (lift (SSet.const a) (𝟙 Δ[1])) ≫ Φ)))) ∧
      ∀ a : ι, ∃ v : (QCoh Y : SSet.{u + 1}) _⦋0⦌, IsPerfectObject Y v ∧
        colourAt (sheafTensorCategory hq Y) v =
          (up ⋙ nerveHoFunctor D ⋙ underlyingToColours (sheafTensorCategory hq Y)).obj a := by
  intro down up W
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  obtain ⟨G, hG, hG₀, hGc, hGe⟩ := exists_transported_modules π hπ hflat H h₀
  obtain ⟨D, Φ, hΦ, hΦ₀, hΦ₁, hΦi⟩ := exists_sheaves_of_systems Y L hd H h₁ G hG hGe W
  refine ⟨G, D, Φ, hG, hG₀, hGc, hΦ, hΦ₀, hΦ₁, hΦi, fun a =>
    ⟨D.app (op ⦋0⦌) (nerveEquiv.symm (up.obj a)), ?_, rfl⟩⟩
  refine isPerfectObject_of_systems π
    (fun _ _ => SemifreeModule.IsRetractOfFinite.isDualisable) Y L hd hπ H G hG hG₀ hGc
    (fun d => hsm d.obj) (fun b d => ?_) hΦ hΦ₀ hΦ₁ hΦi _
  have : Module.FinitePresentation ((levelNerve (AsSmall.up ⋙ r)).obj (levelSet d).1)
      ((eval _ (levelSet d).1).obj ((down ⋙ V).obj b)) :=
    hfp b.down (levelSet d).1 (levelSet d).2.some
  exact SupportConditions.finite_levelSystems (down ⋙ V) (fun a => hV a.down) b d

end DerivedGeometry.Prestack

end
