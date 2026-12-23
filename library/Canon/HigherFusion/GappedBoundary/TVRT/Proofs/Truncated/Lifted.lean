/-
The 2-morphisms of a small 3-category in a larger universe.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.ArrowClasses
import Canon.Lemmas.HigherCat.Proofs.LiftedArrows

/-!
# Lifted 3-categories

The lift of a small 3-uple simplicial space to the next universe has the same 2-morphisms.

## Main results

* `FurtherProofs.TVRT.isEquivalence_hoCatLift`: a small Segal space has the homotopy category of
  its lift.
* `FurtherProofs.TVRT.exists_equivalence_liftedUple`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace CobordismLurie.AnyUniverse AdditionalLemmas

open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)

noncomputable section

namespace FurtherProofs.TVRT

universe u

section HoCat

variable {Z : NUpleSimplicialSpace.{0} 1} {W : NUpleSimplicialSpace.{u} 1}
  (φ : Z ⋙ SSet.uliftFunctor.{u} ⟶ W) [IsIso φ]

/-- Arrows are equivalent exactly when their images are. -/
private theorem isEquivalentObj_homSpaceTo_iff {x y : Z.Obj} (a b : (Z.homSpace x y).Obj) :
    IsEquivalentObj (W.homSpace _ _) (objMap (homSpaceTo φ x y) (ULift.up a))
      (objMap (homSpaceTo φ x y) (ULift.up b)) ↔ IsEquivalentObj (Z.homSpace x y) a b :=
  have := isIso_homSpaceTo φ x y
  have h := bijective_mapπ₀_uliftπ₀ ((homSpaceTo φ x y).app (op (zeroIndex 0)))
  ⟨fun hab => h.1 (a₁ := SSet.π₀.mk a) (a₂ := SSet.π₀.mk b) hab,
    congrArg fun c => SSet.mapπ₀ ((homSpaceTo φ x y).app (op (zeroIndex 0))) (uliftπ₀ c)⟩

/-- The homotopy category of a small Segal space is that of its lift. -/
theorem isEquivalence_hoCatLift (hZ : IsCompleteNFoldSegal Z) (hW : IsCompleteNFoldSegal W) :
    (hoCatLift φ).IsEquivalence where
  faithful := ⟨fun {p q} f g h => by
    obtain ⟨a, rfl⟩ := FusionFieldTheory.exists_homMk_eq hZ (x := p.as) (y := q.as) f
    obtain ⟨b, rfl⟩ := FusionFieldTheory.exists_homMk_eq hZ (x := p.as) (y := q.as) g
    refine hoCat.homMk_eq_of_isEquivalentObj ((isEquivalentObj_homSpaceTo_iff φ a b).1
      ((FusionFieldTheory.homMk_eq_iff hW).1 ?_))
    exact (hoCatLift_map_homMk φ a).symm.trans (h.trans (hoCatLift_map_homMk φ b))⟩
  full := ⟨fun {p q} f => by
    obtain ⟨b, hb⟩ := FusionFieldTheory.exists_homMk_eq hW (x := objMap φ (ULift.up p.as))
      (y := objMap φ (ULift.up q.as)) f
    have := isIso_homSpaceTo φ p.as q.as
    obtain ⟨⟨a⟩, rfl⟩ := ((isIso_iff_bijective
      (((homSpaceTo φ p.as q.as).app (op (zeroIndex 0))).app (op ⦋0⦌))).1 inferInstance).2 b
    exact ⟨hoCat.homMk a, (hoCatLift_map_homMk φ a).trans hb⟩⟩
  essSurj := ⟨fun w => by
    obtain ⟨⟨x⟩, hx⟩ := ((isIso_iff_bijective ((φ.app (op (zeroIndex 1))).app (op ⦋0⦌))).1
      inferInstance).2 w.as
    exact ⟨hoCat.mk x, ⟨eqToIso (congrArg hoCat.mk hx)⟩⟩⟩

include φ in
/-- The homotopy category of a small Segal space is equivalent to that of its lift. -/
theorem nonempty_hoCat_equivalence (hZ : IsCompleteNFoldSegal Z) (hW : IsCompleteNFoldSegal W) :
    Nonempty (hoCat Z ≌ hoCat W) :=
  have := isEquivalence_hoCatLift φ hZ hW
  ⟨(hoCatLift φ).asEquivalence⟩

end HoCat

/-- A small 3-uple simplicial space, one universe up. -/
abbrev liftedUple (X : NUpleSimplicialSpace.{0} 3) : NUpleSimplicialSpace.{1} 3 :=
  X ⋙ SSet.uliftFunctor.{1, 0}

/-- **The 2-morphisms of a lifted 3-category** are those of the given one. -/
theorem exists_equivalence_liftedUple {X : NUpleSimplicialSpace.{0} 3}
    (hX : IsCompleteNFoldSegal X)
    {a b : X.Obj} {f g : (X.homSpace a b).Obj} (d : ((X.homSpace a b).homSpace f g).Obj) :
    ∃ (a' b' : (liftedUple X).Obj) (f' g' : ((liftedUple X).homSpace a' b').Obj)
      (d' : (((liftedUple X).homSpace a' b').homSpace f' g').Obj),
      objMap (doubleArrowMap (liftedUple X) f' g') d' =
        ULift.up (objMap (doubleArrowMap X f g) d) ∧
      ∃ F : hoCat (((liftedUple X).homSpace a' b').homSpace f' g') ⥤
        hoCat ((X.homSpace a b).homSpace f g),
        F.IsEquivalence ∧ Nonempty (F.obj (hoCat.mk d') ≅ hoCat.mk d) := by
  let φ := homSpaceTo (𝟙 (liftedUple X)) a b
  let ψ := homSpaceTo φ f g
  have := isIso_homSpaceTo (𝟙 (liftedUple X)) a b
  have := isIso_homSpaceTo φ f g
  have hY := isCompleteNFoldSegal_homSpace hX a b
  have hY' := isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_uliftFunctor.{1} hX)
    (ULift.up a) (ULift.up b)
  have hψ : (hoCatLift ψ).IsEquivalence :=
    isEquivalence_hoCatLift ψ (isCompleteNFoldSegal_homSpace hY f g)
      (isCompleteNFoldSegal_homSpace hY' (objMap φ (ULift.up f)) (objMap φ (ULift.up g)))
  refine ⟨ULift.up a, ULift.up b, objMap φ (ULift.up f), objMap φ (ULift.up g),
    objMap ψ (ULift.up d), ?_, (hoCatLift ψ).inv, (hoCatLift ψ).isEquivalence_inv,
    ⟨((hoCatLift ψ).asEquivalence.unitIso.app (hoCat.mk d)).symm⟩⟩
  have h1 := congrArg (fun t => t.app (op ⦋0⦌) (ULift.up d))
    (homSpaceTo_fst φ f g (op (zeroIndex 1)))
  have h2 := congrArg (fun t => t.app (op ⦋0⦌)
    (ULift.up (objMap (homSpaceArrow (X.homSpace a b) f g) d)))
    (homSpaceTo_fst (𝟙 (liftedUple X)) a b (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))))
  exact (congrArg (((homSpaceArrow (liftedUple X) (ULift.up a) (ULift.up b)).app
    (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌)) h1).trans h2

end FurtherProofs.TVRT
