import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Adjoints
import Canon.HigherFusion.GappedBoundary.CircleTheory
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Label
import Canon.HigherFusion.GappedBoundary.TruncationInCatC

/-!
# Values at the disc along fully faithful maps to `Cat_ℂ`

A truncation takes values in the endomorphisms of the unit of its target. When all arrows around its
value at the disc are regular and are read in a semisimple category, that category with the object
that reads the disc is its value at the bounding circle along every fully faithful map to `Cat_ℂ`.

* `FurtherProofs.TVRT.HasDiscReading Z B b`: the disc of `Z` is read in `B` as `b`.
* `FurtherProofs.TVRT.isPointedCircleValue_postcomp`: the value in `Cat_ℂ`.
* `FurtherProofs.TVRT.isCompleteNFoldSegal_truncationTarget`: the endomorphisms of the unit are
  complete.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion
  TensorCat

open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace FurtherProofs.TVRT

universe v

/-- Unit objects pass along maps to symmetric monoidal functors from `Γ`. -/
theorem isUnitObj_map {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{1} n} (φ : A ⟶ B)
    (hB : IsSymmetricMonoidal B) {x : (A.obj (1 : ℕ)).Obj} (h : IsUnitObj A x) :
    IsUnitObj B (objMap (φ.app (1 : ℕ)) x) := by
  obtain ⟨-, e, he⟩ := h
  refine ⟨hB, objMap (φ.app (0 : ℕ)) e, ?_⟩
  exact congrArg (fun ψ => objMap ψ e) (φ.naturality (SegalGamma.unitHom (1 : ℕ))) ▸
    isEquivalentObj_objMap _ he

/-- Evaluation at a cell commutes with composition with a map of targets. -/
theorem evalAt_postcomp {A B B' : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (G : B ⟶ B')
    (k : (Fin 2 → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌)
    (Z : (symmMonoidalFun A B).Obj) :
    (symmMonoidalFun.evalAt B' k p).app (op ⦋0⦌) ((symmMonoidalFun.postcomp A G).app (op ⦋0⦌) Z) =
      ((G.app (1 : ℕ)).app k).app (op ⦋0⦌) ((symmMonoidalFun.evalAt B k p).app (op ⦋0⦌) Z) := by
  have h : symmMonoidalFun.postcomp A G ≫ symmMonoidalFun.evalAt B' k p =
      symmMonoidalFun.evalAt B k p ≫ (G.app (1 : ℕ)).app k := coherentNat.postcomp_evalAt _ _ _
  exact congrArg (fun φ => φ.app (op ⦋0⦌) Z) h

/-- Forgetting the ends of an arrow commutes with maps. -/
theorem objMap_homSpaceArrow_map {n : ℕ} {X Y : NUpleSimplicialSpace.{1} (n + 1)} (j : X ⟶ Y)
    {x y : X.Obj} (f : (X.homSpace x y).Obj) :
    objMap (homSpaceArrow Y (objMap j x) (objMap j y)) (objMap (homSpaceMap j x y) f) =
      objMap ((curryMap j).app (op ⦋1⦌)) (objMap (homSpaceArrow X x y) f) := by
  have e : homSpaceMap j x y ≫ homSpaceArrow Y (objMap j x) (objMap j y) =
      homSpaceArrow X x y ≫ (curryMap j).app (op ⦋1⦌) :=
    NatTrans.ext (funext fun k => homSpaceMap_app_comp_fst j x y k)
  exact congrArg (fun t : X.homSpace x y ⟶ Y.curry _⦋1⦌ => objMap t f) e

/-- An arrow at the value of a theory at a cell gives one after composing with a map of targets. -/
theorem isEquivalentObj_evalAt_postcomp {A B B' : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}
    (G : B ⟶ B') (p : ((A.obj (1 : ℕ)).curry _⦋1⦌).Obj) (Z : (symmMonoidalFun A B).Obj)
    {x y : (B.obj (1 : ℕ)).Obj} {f : ((B.obj (1 : ℕ)).homSpace x y).Obj}
    (hf : IsEquivalentObj ((B.obj (1 : ℕ)).curry _⦋1⦌) (objMap (homSpaceArrow _ x y) f)
      ((symmMonoidalFun.evalAt B (op _) p).app (op ⦋0⦌) Z)) :
    IsEquivalentObj ((B'.obj (1 : ℕ)).curry _⦋1⦌)
      (objMap (homSpaceArrow _ (objMap (G.app (1 : ℕ)) x) (objMap (G.app (1 : ℕ)) y))
        (objMap (homSpaceMap (G.app (1 : ℕ)) x y) f))
      ((symmMonoidalFun.evalAt B' (op _) p).app (op ⦋0⦌)
        ((symmMonoidalFun.postcomp A G).app (op ⦋0⦌) Z)) := by
  have h := isEquivalentObj_objMap ((curryMap (G.app (1 : ℕ))).app (op ⦋1⦌)) hf
  rw [← objMap_homSpaceArrow_map] at h
  exact (evalAt_postcomp G _ p Z).symm ▸ h

/-- Arrows between images are read among the arrows between the objects, and all are regular when
those are. -/
theorem exists_reading_of_map {X Y : NUpleSimplicialSpace.{1} 2} (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (j : X ⟶ Y) (x y : X.Obj)
    (hj : IsDwyerKanEquivalence (homSpaceMap j x y)) (hr : ∀ g : (X.homSpace x y).Obj,
      IsRegularArrow g) {B : Type*} [Category* B] (H : hoCat (X.homSpace x y) ⥤ B)
    [H.IsEquivalence] :
    (∀ g : (Y.homSpace (objMap j x) (objMap j y)).Obj, IsRegularArrow g) ∧
      ∃ H' : hoCat (Y.homSpace (objMap j x) (objMap j y)) ⥤ B, H'.IsEquivalence ∧
        ∀ f, Nonempty (H'.obj (hoCat.mk (objMap (homSpaceMap j x y) f)) ≅ H.obj (hoCat.mk f)) := by
  let Q := hoCat.map (homSpaceMap j x y)
  have : Q.IsEquivalence := HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal
    (isCompleteNFoldSegal_homSpace hX x y).1 (isCompleteNFoldSegal_homSpace hY _ _).1 _ hj
  refine ⟨fun g => ?_, Q.inv ⋙ H, inferInstance, fun f =>
    ⟨H.mapIso (Q.asEquivalence.unitIso.app (hoCat.mk f)).symm⟩⟩
  obtain ⟨g₀, ⟨i⟩⟩ := exists_homSpaceMap_iso j x y g
  exact ((hr g₀).map j).of_iso hY i

/-- The theory `Z` has at the disc an arrow out of a unit; the arrows parallel to it are regular and
are read in the category `B`, that arrow as the object `b`. -/
def HasDiscReading {L : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}
    (Z : (symmMonoidalFun framedBordLoop.{1} L).Obj) (B : Type 1) [Category.{0} B] (b : B) : Prop :=
  ∃ (x y : (L.obj (1 : ℕ)).Obj) (f : ((L.obj (1 : ℕ)).homSpace x y).Obj),
    IsUnitObj L x ∧ (∀ g : ((L.obj (1 : ℕ)).homSpace x y).Obj, IsRegularArrow g) ∧
    IsEquivalentObj ((L.obj (1 : ℕ)).curry _⦋1⦌) (objMap (homSpaceArrow _ x y) f)
      ((symmMonoidalFun.evalAt L (op _) boundingDiscLoop.{1}).app (op ⦋0⦌) Z) ∧
    ∃ H : hoCat ((L.obj (1 : ℕ)).homSpace x y) ⥤ B,
      H.IsEquivalence ∧ Nonempty (H.obj (hoCat.mk f) ≅ b)

/-- **The value in `Cat_ℂ`.** If the disc of a theory is read in a semisimple category `B` as the
object `b`, then along every fully faithful map to `Cat_ℂ` the value at the circle is `B` with the
object `b`. -/
theorem isPointedCircleValue_postcomp {K L : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}
    (P : CatCPresentation K) (J : L ⟶ K)
    (hJ : ∀ x y, IsDwyerKanEquivalence (homSpaceMap (J.app (1 : ℕ)) x y))
    (hL : IsCompleteNFoldSegal (L.obj (1 : ℕ))) {Z : (symmMonoidalFun framedBordLoop.{1} L).Obj}
    {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [IsLocallyFinite ℂ B]
    [IsSemisimple B] {b : B} (h : HasDiscReading Z B b) :
    P.IsPointedCircleValue ((symmMonoidalFun.postcomp framedBordLoop.{1} J).app (op ⦋0⦌) Z)
      B b := by
  obtain ⟨x, y, f, hx, hr, hf, H, _, hb⟩ := h
  have hK := P.monoidal.2 (1 : ℕ)
  obtain ⟨hr', H', _, hH'⟩ := exists_reading_of_map hL hK (J.app (1 : ℕ)) x y (hJ x y) hr H
  obtain ⟨A, pt, e, he, hadd, hlin, ⟨i⟩, hpt, -⟩ := exists_label_of_isRegularArrow P
    (isUnitObj_map J P.monoidal.1 hx) (objMap (homSpaceMap (J.app (1 : ℕ)) x y) f) hr' H'
  refine ⟨A, pt, e, he, ⟨hadd, hlin⟩, ⟨i ≪≫ (hH' f).some ≪≫ hb.some⟩,
    isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_arrows hK ⦋1⦌) hpt ?_⟩
  exact isEquivalentObj_evalAt_postcomp J boundingDiscLoop.{1} Z hf

/-- The loops in a complete `Γ`-object are complete. -/
theorem isCompleteNFoldSegal_loopGamma {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{1} (n + 1)}
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ))) (e : (A.obj (0 : ℕ)).Obj) :
    IsCompleteNFoldSegal ((loopGamma 1 A e).obj (1 : ℕ)) :=
  isCompleteNFoldSegal_homSpace hA _ _

/-- The resolution of a complete `Γ`-object is complete. -/
theorem isCompleteNFoldSegal_resolution {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} n}
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ))) :
    IsCompleteNFoldSegal ((symmMonoidalFun.resolution A).obj (1 : ℕ)) :=
  (isCompleteNFoldSegal_iff_of_isWeakEquivalence ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ))
    (fun M => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ M)
    (fun M => hA.2.1 M.unop) fun _ => inferInstance).1 hA

/-- The endomorphisms of the unit of a complete target, in which truncations take values, form a
complete 2-fold Segal space. -/
theorem isCompleteNFoldSegal_truncationTarget {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    (T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj) :
    IsCompleteNFoldSegal ((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)) :=
  isCompleteNFoldSegal_loopGamma (isCompleteNFoldSegal_resolution
    (A := CobordismLurie.liftGamma.{1} A)
      (CobordismLurie.AnyUniverse.isCompleteNFoldSegal_uliftFunctor.{1} hA)) _

end FurtherProofs.TVRT
