/-
Readings along paths compared with the morphisms of paths of arrows.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.StepRows

/-!
# Readings along paths

An isomorphism which reads an arrow at an object along a path of edges is determined by that path,
since an arrow at an object comes from one arrow of the space of arrows.  So the cell of a path of
arrows at the object followed by such a reading is the comparison at the first arrow, followed by
the morphism of the path in the loops and that of the end of the path of edges, backwards.

## Main results

* `FusionFieldTheory.Handles.arrFunctor_obj_injective`: arrows at an object determine their arrows.
* `FusionFieldTheory.Handles.IsReadAlong.map_comp_hom`: **a path of arrows followed by a reading.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (pt isMarked_cells arrFunctor pairPins)

noncomputable section

namespace FusionFieldTheory.Handles

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} {hX : IsCompleteNFoldSegal X} {x : X.Obj}

/-- **An arrow at an object comes from one arrow** of the space of arrows. -/
theorem arrFunctor_obj_injective {a a' : (X.homSpace x x).Obj}
    (h : (arrFunctor hX x x).obj (hoCat.mk a) = (arrFunctor hX x x).obj (hoCat.mk a')) :
    a = a' := by
  have he : ((pairPins X x x).app (op ⦋0⦌)).app (op ⦋0⦌) ((X.homSpace x x).objZero a) =
      ((pairPins X x x).app (op ⦋0⦌)).app (op ⦋0⦌) ((X.homSpace x x).objZero a') :=
    congrArg MarkedArr.edge h
  have h₀ := (Dualizable.isComponentInclusion_pairPins X x x (op ⦋0⦌)).injective (op ⦋0⦌) he
  have hl : ∀ z, (inv (objLevel (X.homSpace x x))).app (op ⦋0⦌)
      ((objLevel (X.homSpace x x)).app (op ⦋0⦌) z) = z := fun z =>
    congrArg (fun t : (X.homSpace x x).obj (op (zeroIndex (n + 1))) ⟶ _ => t.app (op ⦋0⦌) z)
      (IsIso.hom_inv_id (objLevel (X.homSpace x x)))
  exact (hl a).symm.trans ((congrArg _ h₀).trans (hl a'))

variable {Y : NUpleSimplicialSpace.{0} (n + 1)} {L : (pt hX x ⟶ pt hX x) ⥤ hoCat Y}
  {T : X.homSpace x x ⟶ Y} {N : arrFunctor hX x x ⋙ L ≅ hoCat.map T}
  {γ : Δ[1] ⟶ Y.zeroSlice _⦋1⦌} {i : Fin 2} {t : pt hX x ⟶ pt hX x} {z : hoCat Y}
  {ι : L.obj t ≅ z}

/-- **A path of arrows followed by a reading.** The cell of a path from an arrow to one with the
given edge, followed by the reading, is the comparison at the first arrow, followed by the
morphism of the path in the loops and that of the end of the path of edges backwards. -/
theorem IsReadAlong.map_comp_hom (h : IsReadAlong N γ i ι) {a₀ a : (X.homSpace x x).Obj}
    {b : Y.Obj} (ht : (arrFunctor hX x x).obj (hoCat.mk a) = t) (hz : hoCat.mk b = z)
    (π : Δ[1] ⟶ (X.homSpace x x).obj (op (zeroIndex (n + 1))))
    (p₀ : intervalVertex 0 ≫ π = SSet.const a₀) (p₁ : intervalVertex 1 ≫ π = SSet.const a)
    (q₀ : intervalVertex 0 ≫ π ≫ T.app (op (zeroIndex (n + 1))) = SSet.const (objMap T a₀))
    (q₁ : intervalVertex 1 ≫ π ≫ T.app (op (zeroIndex (n + 1))) = SSet.const (objMap T a))
    (u₀ : intervalVertex 0 ≫ edgeEndPath γ i = SSet.const b)
    (u₁ : intervalVertex 1 ≫ edgeEndPath γ i = SSet.const (objMap T a)) :
    L.map ((arrFunctor hX x x).map (pathHom π p₀ p₁) ≫ eqToHom ht) ≫ ι.hom =
      N.hom.app (hoCat.mk a₀) ≫ pathHom (π ≫ T.app (op (zeroIndex (n + 1)))) q₀ q₁ ≫
        (haveI := isIso_pathHom (edgeEndPath γ i) u₀ u₁
         inv (pathHom (edgeEndPath γ i) u₀ u₁)) ≫ eqToHom hz := by
  obtain ⟨a', b', ht', hz', v₀, v₁, hi⟩ := h
  obtain rfl : a' = a := arrFunctor_obj_injective (ht'.trans ht.symm)
  obtain rfl : b' = b := hoCat.mk_bijective.1 (hz'.trans hz.symm)
  subst ht hz
  have := isIso_pathHom (edgeEndPath γ i) u₀ u₁
  have hn := N.hom.naturality (pathHom π p₀ p₁)
  rw [map_pathHom T π p₀ p₁ q₀ q₁] at hn
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hi ⊢
  replace hi : ι.inv ≫ N.hom.app (hoCat.mk a') = pathHom (edgeEndPath γ i) u₀ u₁ := hi
  rw [← cancel_mono ι.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← cancel_mono (N.hom.app (hoCat.mk a'))]
  simp only [Category.assoc, hi]
  exact hn.trans (congrArg (N.hom.app _ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (pathHom (π ≫ T.app _) q₀ q₁ ≫ ·) (IsIso.inv_hom_id _)).trans
      (Category.comp_id _))).symm)

end FusionFieldTheory.Handles
