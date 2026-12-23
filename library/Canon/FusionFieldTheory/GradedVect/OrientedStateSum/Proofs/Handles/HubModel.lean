/-
A fibrant model of the resolution of a target below which a fibrant replacement of a part lies.
-/
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.Loops
import Canon.CobordismLow.Powers.Proofs.Transfer
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SurfaceReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubPins

/-!
# Fibrant models of the resolution under a part

The resolution of a target goes by weak equivalences to a fibrant diagram, and a map of a part
into the target extends, along an injective weak equivalence of the part into a fibrant diagram, to
a map of the two fibrant diagrams.  The arrows at the units of such a diagram form a fibrant hub.

## Main results

* `FusionFieldTheory.Handles.exists_hubModel`: **the model.**
* `FusionFieldTheory.Handles.isInjectivelyFibrant_modelHub`: its hub is fibrant.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory.Handles

/-- The functor of an injectively fibrant diagram has an injectively fibrant diagram. -/
theorem isInjectivelyFibrant_uncurry_ofGammaSpace {n : ℕ} {Z : Canon.GammaSpace.{0} n}
    (hZ : Canon.IsInjectivelyFibrant Z) :
    Canon.IsInjectivelyFibrant (Functor.uncurry.obj (ofGammaSpace Z)) :=
  (hZ.comp_equivalence (CobordismLow.Powers.indexEquivalence n)).of_diagramIso
    (CobordismLow.Powers.uncurryOfGammaSpaceIso Z).symm

variable {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {GZ : Canon.GammaSpace.{0} 3}

/-- **A fibrant model of the resolution under a part.** -/
theorem exists_hubModel (ι : D ⟶ A) (Φ : D ⟶ ofGammaSpace GZ)
    (hΦ : ∀ m K, IsWeakEquivalence ((Φ.app m).app K)) (hmono : ∀ m K, Mono ((Φ.app m).app K)) :
    ∃ (FZ : Canon.GammaSpace.{0} 3) (α : symmMonoidalFun.resolution A ⟶ ofGammaSpace FZ)
      (ω : ofGammaSpace GZ ⟶ ofGammaSpace FZ),
      Canon.IsInjectivelyFibrant FZ ∧ (∀ m K, IsWeakEquivalence ((α.app m).app K)) ∧
        Φ ≫ ω = ι ≫ symmMonoidalFun.resolutionUnit A ≫ α := by
  let B := toGammaSpace (symmMonoidalFun.resolution A)
  let η : B ⟶ Canon.InjectiveReplacement.obj B := Canon.InjectiveReplacement.unit B
  have hη : Canon.IsLevelwiseWeakEquivalence η :=
    Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit B
  have hF : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj B) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun _ ↦
      symmMonoidalFun.kanComplex_resolution_obj_obj A _ _
  let α : symmMonoidalFun.resolution A ⟶ ofGammaSpace (Canon.InjectiveReplacement.obj B) :=
    (HigherBord.fromToGammaSpace _).inv ≫ Functor.whiskerLeft toCanonGamma (Functor.curry.map η)
  have : ∀ d, Mono ((Functor.uncurry.map Φ).app d) := fun d ↦ hmono d.1 d.2
  obtain ⟨v, hv⟩ := isInjectivelyFibrant_uncurry_ofGammaSpace hF (Functor.uncurry.map Φ)
    (NatTrans.mono_of_mono_app _) (fun d ↦ (isWeakEquivalence_iff _).2 (hΦ d.1 d.2))
    (Functor.uncurry.map (ι ≫ symmMonoidalFun.resolutionUnit A ≫ α))
  obtain ⟨ω, hω⟩ := (Functor.fullyFaithfulUncurry (C := SegalGamma)).map_bijective _ _ |>.2 v
  refine ⟨_, α, ω, hF, fun m K ↦ (isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_iff _).1 (hη (toCanonGamma.obj m, K))), ?_⟩
  refine (Functor.fullyFaithfulUncurry (C := SegalGamma)).map_injective ?_
  rw [Functor.map_comp, hω, hv]

open CosliceTwo in
/-- **The hub of a fibrant diagram is fibrant.** -/
theorem isInjectivelyFibrant_modelHub {FZ : Canon.GammaSpace.{0} 3}
    (hF : Canon.IsInjectivelyFibrant FZ) :
    Canon.IsInjectivelyFibrant (modelHub (ofGammaSpace FZ)) := by
  let e : (Fin 2 → SimplexCategory) ≌ (Fin 2 → SimplexCategory) :=
    CategoryTheory.Equivalence.mk hubPlace hubPlace
      (NatIso.ofComponents (fun q ↦ Pi.isoMk fun i ↦ match i with
        | 0 => Iso.refl _
        | 1 => Iso.refl _) (fun {p q} f ↦ funext fun i ↦ by
          fin_cases i <;> exact (Category.comp_id (f _)).trans (Category.id_comp (f _)).symm))
      (NatIso.ofComponents (fun q ↦ Pi.isoMk fun i ↦ match i with
        | 0 => Iso.refl _
        | 1 => Iso.refl _) (fun {p q} f ↦ funext fun i ↦ by
          fin_cases i <;> exact (Category.comp_id (f _)).trans (Category.id_comp (f _)).symm))
  refine ((isInjectivelyFibrant_hubCells (Z := FZ) (m := 1) hF).comp_equivalence e.op).of_diagramIso ?_
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((NatIso.op e.unitIso) ) (modelHub (ofGammaSpace FZ)) ≪≫
      Functor.leftUnitor _

end FusionFieldTheory.Handles
