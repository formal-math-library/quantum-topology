import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PairSpan
import Canon.CobordismProgram.Powers.Proofs.CellMaps
import Canon.HigherCat.GroupoidCompletion
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.Main
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherFusion.GappedBoundary.CoherentHoPullback

/-!
# Diagrams of arrows and diagrams on the point

In a complete fold Segal space diagrams on the point are the objects, and diagrams of composition
witnesses are pairs of diagrams of their sides.

Maps out of walking cells evaluate at the generic cell to the cells of the cobar construction.

## Main results

* `HigherFusion.SplitColimits.pointDiagrams`: objects as diagrams on the point.
* `HigherFusion.SplitColimits.isWeakEquivalence_diagramSides`: witnesses are pairs of their sides.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

namespace HigherFusion.SplitColimits

open CobordismLow.Powers (mapEval cellShape cellPoint)

section Diagrams

variable {n : ℕ} {J J' Y Z : NUpleSimplicialSpace.{0} n}

/-- Restriction along a map of shapes followed by composition with a map, at a level. -/
theorem coherentHom_map_app_eq (i : J' ⟶ J) (β : Y ⟶ Z) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    (coherentHom.map (𝟭 _) rfl i β : coherentHom (𝟭 _) J Y ⟶ coherentHom (𝟭 _) J' Z).app K =
      coherentNat.precomp (i ▷ (NUpleSimplicialSpace.cell.{0} n).obj K.unop) Y ≫
        coherentNat.postcomp _ β := by
  have h : i ⊗ₘ Functor.whiskerRight
      (eqToHom (rfl : 𝟭 (Fin n → SimplexCategory)ᵒᵖ = 𝟭 _))
      ((NUpleSimplicialSpace.cell.{0} n).obj K.unop) =
        i ▷ (NUpleSimplicialSpace.cell.{0} n).obj K.unop := by
    rw [eqToHom_refl, Functor.whiskerRight_id', tensorHom_id]
    rfl
  exact congrArg (fun α => coherentNat.precomp α Y ≫ coherentNat.postcomp _ β) h

/-- Restricting and composing a diagram as an object is restricting and composing it. -/
theorem objMap_coherentHom_map (i : J' ⟶ J) (β : Y ⟶ Z) (D : CoherentMap J Y) :
    objMap (coherentHom.map (𝟭 _) rfl i β : coherentHom (𝟭 _) J Y ⟶ coherentHom (𝟭 _) J' Z)
        (functorObj D) =
      functorObj ((coherentNat.postcomp J' β).app (op ⦋0⦌)
        ((coherentNat.precomp i Y).app (op ⦋0⦌) D)) := by
  have e : coherentNat.precomp (fst J ((NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))) Y ≫
      coherentNat.precomp (i ▷ (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)) Y ≫
        coherentNat.postcomp _ β =
      coherentNat.precomp i Y ≫ coherentNat.postcomp J' β ≫
        coherentNat.precomp (fst J' _) Z := by
    rw [coherentNat.precomp_postcomp, ← Category.assoc, ← Category.assoc,
      ← coherentNat.precomp_comp, ← coherentNat.precomp_comp, whiskerRight_fst]
  exact (congrArg (fun f => f.app (op ⦋0⦌) ((coherentNat.precomp (fst J _) Y).app (op ⦋0⦌) D))
    (coherentHom_map_app_eq i β (op (zeroIndex n)))).trans
      (congrArg (fun f => f.app (op ⦋0⦌) D) e)

/-- Homotopic diagrams are homotopic as objects. -/
theorem π₀_mk_functorObj {D D' : CoherentMap J Y} (h : SSet.π₀.mk D = SSet.π₀.mk D') :
    SSet.π₀.mk (functorObj D) = SSet.π₀.mk (functorObj D') :=
  congrArg (SSet.mapπ₀ (coherentNat.precomp (fst J _) Y)) h

/-- Transformations into a product are pairs of transformations. -/
theorem isIso_lift_postcomp {D : Type} [SmallCategory D] (F A B : D ⥤ SSet.{0}) :
    IsIso (lift (coherentNat.postcomp F (fst A B)) (coherentNat.postcomp F (snd A B))) := by
  have : ∀ l, IsIso ((lift (coherentNat.postcomp F (fst A B))
      (coherentNat.postcomp F (snd A B))).app l) := fun l => by
    rw [isIso_iff_bijective]
    refine ⟨fun φ ψ h => Subtype.ext (funext fun m => funext fun σ => ?_), fun p => ?_⟩
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · exact congrFun (congrFun (congrArg (fun q => q.1.1) h) m) σ
      · exact congrFun (congrFun (congrArg (fun q => q.2.1) h) m) σ
    · refine ⟨⟨fun m σ => lift (p.1.1 m σ) (p.2.1 m σ), fun k m θ σ => ?_⟩, Prod.ext ?_ ?_⟩
      · exact CartesianMonoidalCategory.hom_ext _ _ (p.1.2 k m θ σ) (p.2.2 k m θ σ)
      · exact Subtype.ext (funext fun m => funext fun σ => lift_fst _ _)
      · exact Subtype.ext (funext fun m => funext fun σ => lift_snd _ _)
  exact NatIso.isIso_of_isIso_app _

end Diagrams

section Point

variable {n : ℕ} {J : Type} [SmallCategory J]

/-- Restriction of maps followed by evaluation is evaluation at the image. -/
theorem precomp_comp_mapEval {F F' G : J ⥤ SSet.{0}} (α : F' ⟶ F) (j : J)
    (x : (F'.obj j) _⦋0⦌) :
    Canon.mapSpace.precomp α G ≫ mapEval F' G j x =
      mapEval F G j ((α.app j).app (op ⦋0⦌) x) := by
  ext l φ
  exact congrArg (fun t => (φ.app j).app l (t, Canon.mapSpace.idSimplex l))
    (NatTrans.naturality_apply (α.app j) (SimplexCategory.const l.unop ⦋0⦌ 0).op x)

/-- Evaluation followed by a map of the diagram is evaluation at the image. -/
theorem mapEval_comp_map (F G : J ⥤ SSet.{0}) {j j' : J} (u : j ⟶ j') (x : (F.obj j) _⦋0⦌) :
    mapEval F G j x ≫ G.map u = mapEval F G j' ((F.map u).app (op ⦋0⦌) x) := by
  ext l φ
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality u) l) _).symm.trans ?_
  exact congrArg (fun t => (φ.app j').app l (t, Canon.mapSpace.idSimplex l))
    (NatTrans.naturality_apply (F.map u) (SimplexCategory.const l.unop ⦋0⦌ 0).op x)

/-- The point paired with the generic cell. -/
abbrev genericPair (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((NUpleSimplicialSpace.const n Δ[0] ⊗ cellShape K.unop).obj K) _⦋0⦌ :=
  (SSet.stdSimplex.obj₀Equiv.symm 0, cellPoint (𝟙 K.unop))

/-- Evaluation of diagrams on the point at the generic cells, among maps into the cobar
construction. -/
def pointEval (Y : NUpleSimplicialSpace.{0} n) :
    coherentHom (𝟭 _) (NUpleSimplicialSpace.const n Δ[0]) Y ⟶
      Canon.InjectiveReplacement.obj Y where
  app K :=
    (Bridge.coherentNatIso (NUpleSimplicialSpace.const n Δ[0] ⊗ cellShape K.unop) Y).hom ≫
      mapEval _ _ K (genericPair K)
  naturality K K' f := by
    let α : NUpleSimplicialSpace.const n Δ[0] ⊗ cellShape K'.unop ⟶
        NUpleSimplicialSpace.const n Δ[0] ⊗ cellShape K.unop :=
      _ ◁ (NUpleSimplicialSpace.cell.{0} n).map f.unop
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (Bridge.precomp_coherentNatIso α Y))).trans
      ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
    refine congrArg (_ ≫ ·) ?_
    rw [precomp_comp_mapEval, mapEval_comp_map]
    exact congrArg (mapEval _ _ K') (Prod.ext
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
      (congrArg ULift.up (congrArg (Quot.mk _)
        ((Category.id_comp f.unop).trans (Category.comp_id f.unop).symm))))

/-- The value of the constant diagram at an object is the object. -/
theorem objMap_pointEval_constDiagram {Y : NUpleSimplicialSpace.{0} n} (y : Y.Obj) :
    objMap (pointEval Y) (functorObj (constDiagram (NUpleSimplicialSpace.const n Δ[0]) Y y)) =
      objMap (Canon.InjectiveReplacement.unit Y) y := by
  let p : NUpleSimplicialSpace.const n Δ[0] ⊗ cellShape (zeroIndex n) ⟶ Y :=
    fst _ _ ≫ toPoint _ ≫ pointMap Y y
  have e : functorObj (constDiagram (NUpleSimplicialSpace.const n Δ[0]) Y y) =
      coherentNat.ofNatTrans p :=
    coherentNat.precomp_ofNatTrans (fst _ _) (toPoint _ ≫ pointMap Y y)
  rw [e]
  refine (congrArg ((mapEval _ _ _ (genericPair (op (zeroIndex n)))).app (op ⦋0⦌))
    (Condensation.coherentNatIso_ofNatTrans p)).trans ?_
  refine congrArg ((Canon.InjectiveReplacement.unit Y).app _ |>.app (op ⦋0⦌)) ?_
  refine (const_app_vertex _ _).trans ?_
  rw [toZero_zeroIndex, op_id, Y.map_id]
  rfl

variable {Y : NUpleSimplicialSpace.{0} (n + 1)} (hY : IsCompleteNFoldSegal Y)

include hY in
/-- Evaluation of diagrams on the point is a levelwise weak equivalence. -/
theorem isWeakEquivalence_pointEval_app (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((pointEval Y).app K) := by
  have kY : ∀ l, SSet.KanComplex (Y.obj l) := hY.1.kanComplex_level
  have hG := Canon.InjectiveReplacement.isInjectivelyFibrant kY
  have hN : Canon.MultiSimplicialSpace.IsNFoldSegalSpace (Canon.InjectiveReplacement.obj Y) :=
    (Bridge.canon_isNFoldSegalSpace hY.1 kY).of_levelwise
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y) hG.kanComplex_obj
  let s : cellShape K.unop ⟶ NUpleSimplicialSpace.const (n + 1) Δ[0] ⊗ cellShape K.unop :=
    lift (toPoint _) (𝟙 _)
  have hs : IsIso s := by
    refine ⟨snd _ _, lift_snd _ _, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · exact NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simp [s]
  have : IsIso (Canon.mapSpace.precomp s (Canon.InjectiveReplacement.obj Y)) :=
    Iso.isIso_inv (Canon.mapSpace.isoOfIso (asIso s) _)
  refine (isWeakEquivalence_of_isIso (Bridge.coherentNatIso
    (NUpleSimplicialSpace.const (n + 1) Δ[0] ⊗ cellShape K.unop) Y).hom).comp ?_
  have h := (Bridge.isWeakEquivalence_iff _).1 ((Canon.IsWeakEquivalence.of_isIso
    (Canon.mapSpace.precomp s (Canon.InjectiveReplacement.obj Y))).comp
      (CobordismProgram.Powers.isWeakEquivalence_mapEval_cellShape hG hN K.unop))
  rw [precomp_comp_mapEval] at h
  convert h using 2
  exact Prod.ext
    (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)) rfl

include hY in
/-- The diagrams on the point in a complete space form a complete space. -/
theorem isCompleteNFoldSegal_pointDiagrams :
    IsCompleteNFoldSegal (coherentHom (𝟭 _) (NUpleSimplicialSpace.const (n + 1) Δ[0]) Y) ∧
      IsCompleteNFoldSegal (Canon.InjectiveReplacement.obj Y) := by
  have kY : ∀ l, SSet.KanComplex (Y.obj l) := hY.1.kanComplex_level
  have hG := Canon.InjectiveReplacement.isInjectivelyFibrant kY
  have hu : ∀ l, IsWeakEquivalence ((Canon.InjectiveReplacement.unit Y).app l) := fun l =>
    (Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y l)
  have hR := (isCompleteNFoldSegal_iff_of_isWeakEquivalence (Canon.InjectiveReplacement.unit Y)
    hu kY hG.kanComplex_obj).1 hY
  exact ⟨(isCompleteNFoldSegal_iff_of_isWeakEquivalence (pointEval Y)
    (isWeakEquivalence_pointEval_app hY) (fun _ => Bridge.kanComplex_coherentNat _ kY)
    hG.kanComplex_obj).2 hR, hR⟩

end Point

/-- A levelwise weak equivalence to a fold Segal space is an equivalence of homotopy
categories. -/
theorem isEquivalence_map_of_levels {n : ℕ} {U V : NUpleSimplicialSpace.{0} (n + 1)} (f : U ⟶ V)
    (hU : IsNFoldSegal U) (hV : IsNFoldSegal V) (h : ∀ K, IsWeakEquivalence (f.app K)) :
    (hoCat.map f).IsEquivalence :=
  HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal hU hV f
    (isDwyerKanEquivalence_of_levels f hU.kanComplex_level hV.kanComplex_level h)

/-- The unit of the cobar construction is an equivalence of homotopy categories. -/
theorem isEquivalence_map_unit {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 1)}
    (hY : IsCompleteNFoldSegal Y) :
    (hoCat.map (Canon.InjectiveReplacement.unit Y)).IsEquivalence :=
  isEquivalence_map_of_levels _ hY.1 (isCompleteNFoldSegal_pointDiagrams hY).2.1 fun K =>
    (Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y K)

section Constant

variable {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 1)} (hY : IsCompleteNFoldSegal Y)

/-- An object as a diagram on the point, as a functor of homotopy categories. -/
def pointDiagrams :
    hoCat Y ⥤ hoCat (coherentHom (𝟭 _) (NUpleSimplicialSpace.const (n + 1) Δ[0]) Y) :=
  have := isEquivalence_map_of_levels (pointEval Y) (isCompleteNFoldSegal_pointDiagrams hY).1.1
    (isCompleteNFoldSegal_pointDiagrams hY).2.1 (isWeakEquivalence_pointEval_app hY)
  hoCat.map (Canon.InjectiveReplacement.unit Y) ⋙
    (hoCat.map (pointEval Y)).asEquivalence.inverse

/-- The functor sends an object to its constant diagram. -/
theorem nonempty_pointDiagrams_iso (y : Y.Obj) :
    Nonempty ((pointDiagrams hY).obj (hoCat.mk y) ≅
      hoCat.mk (functorObj (constDiagram (NUpleSimplicialSpace.const (n + 1) Δ[0]) Y y))) := by
  have := isEquivalence_map_of_levels (pointEval Y) (isCompleteNFoldSegal_pointDiagrams hY).1.1
    (isCompleteNFoldSegal_pointDiagrams hY).2.1 (isWeakEquivalence_pointEval_app hY)
  exact ⟨(hoCat.map (pointEval Y)).asEquivalence.inverse.mapIso
    (eqToIso ((hoCat.map_obj_mk _ y).trans ((congrArg hoCat.mk
      (objMap_pointEval_constDiagram y).symm).trans (hoCat.map_obj_mk _ _).symm))) ≪≫
      ((hoCat.map (pointEval Y)).asEquivalence.unitIso.app _).symm⟩

end Constant

section Composition

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {J : NUpleSimplicialSpace.{0} (n + 1)} {a b d : X.Obj}

/-- The two sides of diagrams of witnesses. -/
def diagramSides :
    coherentHom (𝟭 _) J (X.compSpace a b d) ⟶
      coherentHom (𝟭 _) J (X.homSpace a b) ⊗ coherentHom (𝟭 _) J (X.homSpace b d) :=
  lift (coherentHom.map (𝟭 _) rfl (𝟙 J) (X.compFirst a b d))
    (coherentHom.map (𝟭 _) rfl (𝟙 J) (X.compSecond a b d))

include hX in
/-- Diagrams of witnesses are pairs of diagrams of their sides. -/
theorem isWeakEquivalence_diagramSides (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      (diagramSides.app K : (coherentHom (𝟭 _) J (X.compSpace a b d)).obj K ⟶ _) := by
  have h := isPairSpan_comp hX a b d
  let F := J ⊗ (NUpleSimplicialSpace.cell.{0} (n + 1)).obj K.unop
  have := isIso_lift_postcomp F (X.homSpace a b) (X.homSpace b d)
  have kT : ∀ l, SSet.KanComplex ((X.homSpace a b ⊗ X.homSpace b d).obj l) := fun l =>
    have := h.fst_complete.1.kanComplex_level l
    have := h.snd_complete.1.kanComplex_level l
    kanComplex_tensor _ _
  have hw := (Bridge.isWeakEquivalence_postcomp F h.weak h.segal.kanComplex_level kT).comp
    (isWeakEquivalence_of_isIso (lift (coherentNat.postcomp F (fst (X.homSpace a b) _))
      (coherentNat.postcomp F (snd _ (X.homSpace b d)))))
  rw [comp_lift, ← coherentNat.postcomp_comp, ← coherentNat.postcomp_comp, lift_fst,
    lift_snd] at hw
  have e : ∀ {Z : NUpleSimplicialSpace.{0} (n + 1)} (β : X.compSpace a b d ⟶ Z),
      (coherentHom.map (𝟭 _) rfl (𝟙 J) β : coherentHom (𝟭 _) J (X.compSpace a b d) ⟶
        coherentHom (𝟭 _) J Z).app K = coherentNat.postcomp F β := fun β => by
    rw [coherentHom_map_app_eq, id_whiskerRight, coherentNat.precomp_id, Category.id_comp]
  rw [← e, ← e] at hw
  exact hw

/-- A given diagram paired with constant diagrams of second arrows. -/
def diagramPair (D : CoherentMap J (X.homSpace a b)) :
    coherentHom (𝟭 _) (NUpleSimplicialSpace.const (n + 1) Δ[0]) (X.homSpace b d) ⟶
      coherentHom (𝟭 _) J (X.homSpace a b) ⊗ coherentHom (𝟭 _) J (X.homSpace b d) :=
  lift (NUpleSimplicialSpace.constAt _ (functorObj D))
    (coherentHom.map (𝟭 _) rfl (toPoint J) (𝟙 (X.homSpace b d)))

/-- The projections of the sides of witnesses of diagrams. -/
theorem diagramSides_fst_snd :
    diagramSides (J := J) (a := a) (b := b) (d := d) ≫ fst _ _ =
        coherentHom.map (𝟭 _) rfl (𝟙 J) (X.compFirst a b d) ∧
      diagramSides (J := J) (a := a) (b := b) (d := d) ≫ snd _ _ =
        coherentHom.map (𝟭 _) rfl (𝟙 J) (X.compSecond a b d) :=
  ⟨lift_fst _ _, lift_snd _ _⟩

/-- Restriction of diagrams along a map of shapes. -/
abbrev restrictDiagrams {J' : NUpleSimplicialSpace.{0} (n + 1)} (i : J' ⟶ J)
    (Y : NUpleSimplicialSpace.{0} (n + 1)) :
    coherentHom (𝟭 _) J Y ⟶ coherentHom (𝟭 _) J' Y :=
  coherentHom.map (𝟭 _) rfl i (𝟙 Y)

end Composition

end HigherFusion.SplitColimits
