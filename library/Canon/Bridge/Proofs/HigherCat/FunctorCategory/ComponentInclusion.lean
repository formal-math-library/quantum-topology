import Canon.Bridge.Proofs.HigherCat.Completion.Extension
import Canon.CobordismLow.Powers.Proofs.Cell
import Canon.CobordismLow.Powers.Proofs.Principle
import Canon.CobordismLow.Powers.Proofs.Transfer
import Canon.Lemmas.HigherCat.CoherentComponentInclusion

/-!
# Symmetric monoidal functors into a union of components

A map of `Γ`-objects that includes unions of path components at every index induces an isomorphism
of spaces of symmetric monoidal functors out of `B`, as soon as every strict map of `B` to an
injectively fibrant model of the target takes its values over these components.

## Main results

* `HigherCat.Bridge.isIso_postcomp_core_of_images`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open CobordismLow.Powers (Index Diagram ofIndex indexEquivalence cellDiagram toCoherentNat)
open CobordismLow.DualLink (IsComponentInclusion)
open Canon (mapSpace)

namespace HigherCat.Bridge

variable {n : ℕ}

/-- Coherent transformations into components are all of them when the values of the strict maps
to an injectively fibrant model lie over the components. -/
theorem isIso_postcomp_of_model {F G₀ G G' : Diagram n} {i : G₀ ⟶ G}
    (hi : ∀ d, IsComponentInclusion (i.app d)) (β : G ⟶ G')
    (hG' : Canon.IsInjectivelyFibrant G')
    (h : ∀ (f : F ⟶ G') (d : Index n) (x : (F.obj d) _⦋0⦌) (c : (G.obj d) _⦋0⦌),
      SSet.π₀.mk ((β.app d).app (op ⦋0⦌) c) = SSet.π₀.mk ((f.app d).app (op ⦋0⦌) x) →
        c ∈ Set.range ((i.app d).app (op ⦋0⦌))) :
    IsIso (coherentNat.postcomp F i) := by
  refine coherentNat.isIso_postcomp_of_isComponentInclusion hi fun φ d x => ?_
  obtain ⟨u, hu⟩ := ((isWeakEquivalence_iff _).1
    (CobordismLow.Powers.isWeakEquivalence_toCoherentNat F hG')).bijective_mapπ₀.2
      (SSet.π₀.mk ((coherentNat.postcomp F β).app (op ⦋0⦌) φ))
  obtain ⟨w, rfl⟩ := u.mk_surjective
  obtain ⟨f, rfl⟩ := mapSpace.ofHom_surjective w
  rw [SSet.mapπ₀_mk] at hu
  refine h f d x _ ?_
  have e := congrArg (SSet.mapπ₀ (coherentNat.evalAt (F := F) (G := G') d x)) hu
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  have e₁ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (coherentNat.postcomp_evalAt (F := F) β d x) (op ⦋0⦌)) φ
  have e₂ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (CobordismLow.Powers.toCoherentNat_comp_evalAt F G' d x) (op ⦋0⦌))
      (mapSpace.ofHom f)
  refine Eq.trans (congrArg SSet.π₀.mk e₁.symm) (e.symm.trans (congrArg SSet.π₀.mk
    (e₂.trans ?_)))
  refine congrArg ((f.app d).app (op ⦋0⦌)) ?_
  exact (congrArg (fun t => (F.obj d).map (Quiver.Hom.op t) x)
    (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (ConcreteCategory.congr_hom ((F.obj d).map_id _) x)

variable {B C D₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Composition with a map that includes, at every index, components containing all values of the
maps from `B` to an injectively fibrant model is an isomorphism of the spaces of symmetric monoidal
functors out of `B`. -/
theorem isIso_postcomp_core_of_images {i : D₀ ⟶ C}
    (hi : ∀ m K, IsComponentInclusion ((i.app m).app K))
    {P : Canon.GammaSpace.{0} n} (hP : Canon.IsInjectivelyFibrant P)
    (r : C ⟶ ofGammaSpace P)
    (h : ∀ (f : toGammaSpace B ⟶ P) (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
      (x : ((toGammaSpace B).obj (toCanonGamma.obj m, K)) _⦋0⦌) (c : ((C.obj m).obj K) _⦋0⦌),
      SSet.π₀.mk (((r.app m).app K).app (op ⦋0⦌) c) =
        SSet.π₀.mk (X := ((ofGammaSpace P).obj m).obj K)
          ((f.app (toCanonGamma.obj m, K)).app (op ⦋0⦌) x) →
      c ∈ Set.range (((i.app m).app K).app (op ⦋0⦌))) :
    IsIso (coherentNat.postcomp (Functor.uncurry.obj B ⊗ cellDiagram (zeroIndex n))
      (Functor.uncurry.map i)) := by
  refine isIso_postcomp_of_model (fun d => hi d.1 d.2)
    (Functor.uncurry.map r ≫ (CobordismLow.Powers.uncurryOfGammaSpaceIso P).hom)
    (hP.comp_equivalence (indexEquivalence n)) fun g d x c e => ?_
  have := CobordismLow.Powers.isIso_fst_zeroCell (Functor.uncurry.obj B)
  let p : Functor.uncurry.obj B ⊗ cellDiagram (zeroIndex n) ⟶ Functor.uncurry.obj B := fst _ _
  let s : Functor.uncurry.obj B ⟶ Functor.uncurry.obj B ⊗ cellDiagram (zeroIndex n) := inv p
  let g' : ofIndex (toGammaSpace B) ⟶ ofIndex P :=
    (CobordismLow.Powers.uncurryToGammaSpaceIso B).inv ≫ s ≫ g
  let f : toGammaSpace B ⟶ P :=
    ((Functor.FullyFaithful.ofFullyFaithful
      ((Functor.whiskeringLeft _ _ SSet.{0}).obj (indexEquivalence n).functor)).preimage g')
  have hf : Functor.whiskerLeft (indexEquivalence n).functor f = g' :=
    (Functor.FullyFaithful.ofFullyFaithful
      ((Functor.whiskeringLeft _ _ SSet.{0}).obj (indexEquivalence n).functor)).map_preimage g'
  refine h f d.1 d.2 x.1 c (Eq.trans ?_ (e.trans (congrArg SSet.π₀.mk ?_)))
  · rfl
  · refine Eq.trans ?_ (congrArg (fun t => (t.app d).app (op ⦋0⦌) x.1) hf).symm
    have e₀ : ((s.app d).app (op ⦋0⦌)) ((p.app d).app (op ⦋0⦌) x) = x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (IsIso.hom_inv_id p) d) (op ⦋0⦌)) x
    exact congrArg ((g.app d).app (op ⦋0⦌)) e₀.symm

end HigherCat.Bridge
