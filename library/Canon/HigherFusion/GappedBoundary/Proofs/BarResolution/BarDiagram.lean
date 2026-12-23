import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.TwoModules
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherFusion.GappedBoundary.CoherentHoPullback

/-!
# Bar resolutions of modules

A left module and a right module on the unit over one algebra have a bar resolution: the two
glue, the right module is read through `C⟨2⟩` with second factor the unit, and the part between
the outer objects lifts to the arrows between them, as its two ends are constant.

## Main results

* `HigherFusion.BarResolution.exists_shape_lift`: diagrams of cells between two objects lift.
* `HigherFusion.BarResolution.exists_arrow_lift`: the part between the outer objects lifts.
* `HigherFusion.BarResolution.isBarDiagram_of_arrowPart`: lifts of that part are bar diagrams.
* `HigherFusion.BarResolution.exists_isBarDiagram`: bar resolutions exist.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open HigherFusion.Condensation
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

namespace MonadModulesCell

/-- The two outer objects of the monad with two modules, as the ends of a term of the bar
resolution. -/
def outerObject (i : Fin 2) : (moduleCells Set.univ).obj (op (zeroIndex 3)) :=
  ⟨MonadModulesCell.restrict (a := ⦋1⦌) (b := ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _)
    (BarIndex.toModulesCell (ComposableArrows.mk₀ ((0 : ℕ) : BarIndex))), fun _ => trivial⟩

end MonadModulesCell

namespace BarResolution

section Constant

variable {n : ℕ}

/-- The transformation of a diagram to the point. -/
def toPointShape (S : NUpleSimplicialSpace.{0} n) : S ⟶ NUpleSimplicialSpace.const n Δ[0] where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

variable {S X Y : NUpleSimplicialSpace.{0} n}

/-- Images of constant diagrams are constant. -/
theorem postcomp_constDiagram (f : X ⟶ Y) (x : X.Obj) :
    (coherentNat.postcomp S f).app (op ⦋0⦌) (constDiagram S X x) =
      constDiagram S Y (objMap f x) := by
  refine (coherentNat.postcomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_)
  ext K : 2
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  exact congrArg (fun t => t.app (op ⦋0⦌) x) (f.naturality (toZero K.unop).op)

/-- Objects in one path component have homotopic constant diagrams. -/
theorem π₀_constDiagram_congr {x x' : X.Obj} (h : SSet.π₀.mk x = SSet.π₀.mk x') :
    SSet.π₀.mk (constDiagram S X x) = SSet.π₀.mk (constDiagram S X x') := by
  let c : (Functor.const _).obj (X.obj (op (zeroIndex n))) ⟶ X :=
    { app := fun K => X.map (toZero K.unop).op
      naturality := fun K K' φ => by
        refine (Category.id_comp _).trans ?_
        rw [← X.map_comp]
        exact congrArg X.map (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)) }
  have e : ∀ v : X.Obj, (coherentNat.constMap S c).app (op ⦋0⦌) v = constDiagram S X v :=
    fun v => (coherentNat.constMap_app_zero _ _ v).trans (congrArg coherentNat.ofNatTrans
      (NatTrans.ext (funext fun K =>
        (SSet.const_comp _ _).trans (SSet.comp_const _ _).symm)))
  rw [← e, ← e]
  exact congrArg (SSet.mapπ₀ (coherentNat.constMap S c)) h

end Constant

section Ends

/-- The map from arrows to the pairs of their ends. -/
def endsMap (X : NUpleSimplicialSpace.{0} 3) :
    X.curry _⦋1⦌ ⟶ X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ :=
  lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- The degenerate images of a pair of objects. -/
def pairPoint (X : NUpleSimplicialSpace.{0} 3) (x y : X.Obj) :
    NUpleSimplicialSpace.const 2 Δ[0] ⟶ X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ :=
  lift (X.objPoint x) (X.objPoint y)

variable {J : Type} [SmallCategory J] {S : Set (Fin 3)}
  (ι : chainShape J ⟶ arrowIndexFunctor ⋙ moduleSubShape S)
  (o : Fin 2 → (moduleCells S).obj (op (zeroIndex 3)))
  (hι : ∀ K (m : SimplexCategoryᵒᵖ) (σ : ((chainShape J).obj K).obj m) (i : Fin 2),
    (show (moduleCells S).obj (arrowIndexFunctor.obj K) from (ι.app K).app m σ).1.obj i =
      (o i).1.obj 0)

include hι in
/-- An end of a strict diagram of cells between two objects is constant at the value there. -/
theorem shape_comp_end {B : NUpleSimplicialSpace.{0} 3} (G : moduleSubShape S ⟶ B) (i : Fin 2) :
    (ι ≫ Functor.whiskerLeft arrowIndexFunctor G) ≫
        B.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
      toPointShape (chainShape J) ≫
        B.objPoint ((G.app (op (zeroIndex 3))).app (op ⦋0⦌) (o i)) := by
  refine NatTrans.ext (funext fun K => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun (σ : ((chainShape J).obj K).obj m) => ?_)
  let L : (Fin 3 → SimplexCategory)ᵒᵖ := op ((consFunctor 2).obj (⦋0⦌, K.unop))
  let φ : arrowIndexFunctor.obj K ⟶ L :=
    ((consFunctor 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 K.unop) :
      ((⦋0⦌, K.unop) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋1⦌, K.unop))).op
  let z : op (zeroIndex 3) ⟶ L := (toZero L.unop).op
  let w : (moduleCells S).obj (arrowIndexFunctor.obj K) := (ι.app K).app m σ
  have e : (moduleCells S).map φ w = (moduleCells S).map z (o i) :=
    Subtype.ext (MonadModulesCell.eq_of_obj_eq _ _ (funext fun _ => hι K m σ i))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality φ) m) w).symm.trans
    ((congrArg ((G.app L).app m) e).trans ?_)
  refine (NatTrans.naturality_apply (G.app L) (SimplexCategory.const m.unop ⦋0⦌ 0).op
    ((moduleCells S).map z (o i))).trans ?_
  exact congrArg ((B.obj L).map _) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (G.naturality z) (op ⦋0⦌)) (o i))

/-- Pairs of objects in one path component give homotopic constant diagrams of pairs. -/
theorem π₀_pairPoint_congr {X : NUpleSimplicialSpace.{0} 3} (kX : ∀ K, SSet.KanComplex (X.obj K))
    (S : NUpleSimplicialSpace.{0} 2) {x x' y y' : X.Obj} (hx : SSet.π₀.mk x = SSet.π₀.mk x')
    (hy : SSet.π₀.mk y = SSet.π₀.mk y') :
    SSet.π₀.mk (coherentNat.ofNatTrans (toPointShape S ≫ pairPoint X x y)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (toPointShape S ≫ pairPoint X x' y')) := by
  let A : SSet.{0} := X.obj (op (zeroIndex 3))
  have : SSet.KanComplex A := kX _
  let c₁ : (Functor.const _).obj A ⟶ X.curry _⦋0⦌ :=
    { app := fun K => X.map (toZero ((consFunctor 2).obj (⦋0⦌, K.unop))).op
      naturality := fun K K' φ => by
        refine (Category.id_comp _).trans
          ((congrArg X.map (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))).trans (X.map_comp _ _)) }
  let c : (Functor.const _).obj (A ⊗ A) ⟶ X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ :=
    lift ((Functor.const _).map (fst A A) ≫ c₁) ((Functor.const _).map (snd A A) ≫ c₁)
  have e : ∀ u v : X.Obj, (coherentNat.constMap S c).app (op ⦋0⦌) (u, v) =
      coherentNat.ofNatTrans (toPointShape S ≫ pairPoint X u v) := fun u v => by
    refine (coherentNat.constMap_app_zero _ _ _).trans (congrArg coherentNat.ofNatTrans ?_)
    refine NatTrans.ext (funext fun K => ?_)
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun _ => ?_
    have h := fun t : X.Obj => NatTrans.naturality_apply
      (X.map (toZero ((consFunctor 2).obj (⦋0⦌, K.unop))).op)
      (SimplexCategory.const m.unop ⦋0⦌ 0).op t
    exact Prod.ext (h u) (h v)
  obtain ⟨e₁⟩ := nonempty_edge_of_π₀_mk_eq _ hx
  obtain ⟨e₂⟩ := nonempty_edge_of_π₀_mk_eq _ hy
  have h : SSet.π₀.mk (X := A ⊗ A) (x, y) = SSet.π₀.mk (x', y') :=
    SSet.π₀.sound (SSet.Edge.mk (e₁.edge, e₂.edge) (Prod.ext e₁.src_eq e₂.src_eq)
      (Prod.ext e₁.tgt_eq e₂.tgt_eq))
  rw [← e, ← e]
  exact congrArg (SSet.mapπ₀ (coherentNat.constMap S c)) h

/-- A map carries pairs of degenerate images to pairs of degenerate images. -/
theorem pairPoint_comp {X Y : NUpleSimplicialSpace.{0} 3} (f : X ⟶ Y) (x y : X.Obj) :
    pairPoint X x y ≫ ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)) =
      pairPoint Y (objMap f x) (objMap f y) := by
  rw [pairPoint, lift_map, objPoint_comp_curryMap, objPoint_comp_curryMap, pairPoint]

include hι in
/-- A diagram of cells between two objects of a coherent diagram lifts to the arrows between
objects in the path components of its values there. -/
theorem exists_shape_lift {X : NUpleSimplicialSpace.{0} 3} (kX : ∀ K, SSet.KanComplex (X.obj K))
    (G : CoherentMap (moduleSubShape S) X) {x y : X.Obj}
    (hx : SSet.π₀.mk (cellValue G (op (zeroIndex 3)) (o 0)) = SSet.π₀.mk x)
    (hy : SSet.π₀.mk (cellValue G (op (zeroIndex 3)) (o 1)) = SSet.π₀.mk y) :
    ∃ D : CoherentMap (chainShape J) (X.homSpace x y),
      SSet.π₀.mk ((coherentNat.postcomp (chainShape J)
          (homSpaceArrow X x y)).app (op ⦋0⦌) D) =
        SSet.π₀.mk ((coherentNat.precomp ι (arrowIndexFunctor ⋙ X)).app (op ⦋0⦌)
          ((coherentNat.reindex arrowIndexFunctor (moduleSubShape S) X).app (op ⦋0⦌) G)) := by
  let B : NUpleSimplicialSpace.{0} 3 := Canon.InjectiveReplacement.obj X
  let q : X ⟶ B := Canon.InjectiveReplacement.unit X
  have hB : Canon.IsInjectivelyFibrant B := Canon.InjectiveReplacement.isInjectivelyFibrant kX
  have hq : ∀ K, IsWeakEquivalence (q.app K) := fun K => (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit X K)
  obtain ⟨G₀, hG₀⟩ := exists_ofNatTrans_eq hB
    (SSet.mapπ₀ (coherentNat.postcomp (moduleSubShape S) q) (SSet.π₀.mk G))
  rw [SSet.mapπ₀_mk] at hG₀
  let H := (coherentNat.precomp ι (arrowIndexFunctor ⋙ X)).app (op ⦋0⦌)
    ((coherentNat.reindex arrowIndexFunctor (moduleSubShape S) X).app (op ⦋0⦌) G)
  let p : X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ ⟶ B.curry _⦋0⦌ ⊗ B.curry _⦋0⦌ :=
    (curryMap q).app (op ⦋0⦌) ⊗ₘ (curryMap q).app (op ⦋0⦌)
  have k₂ : ∀ K, SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) := fun K => by
    have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
    exact kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have k₂' : ∀ K, SSet.KanComplex ((B.curry _⦋0⦌ ⊗ B.curry _⦋0⦌).obj K) := fun K => by
    have : SSet.KanComplex ((B.curry _⦋0⦌).obj K) := hB.kanComplex_obj _
    exact kanComplex_tensor ((B.curry _⦋0⦌).obj K) ((B.curry _⦋0⦌).obj K)
  have hp : ∀ K, IsWeakEquivalence (p.app K) := fun K => by
    have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
    have : SSet.KanComplex ((B.curry _⦋0⦌).obj K) := hB.kanComplex_obj _
    exact isWeakEquivalence_tensorHom_of_kanComplex (hq _) (hq _)
  have hends : endsMap X ≫ p = Functor.whiskerLeft arrowIndexFunctor q ≫ endsMap B := by
    refine (lift_map _ _ _ _).trans (Eq.trans ?_ (comp_lift _ _ _).symm)
    exact congrArg₂ (fun a b => lift a b) ((curryMap q).naturality _) ((curryMap q).naturality _)
  have hv : ∀ w, SSet.π₀.mk ((G₀.app (op (zeroIndex 3))).app (op ⦋0⦌) w) =
      SSet.π₀.mk (objMap q (cellValue G (op (zeroIndex 3)) w)) := fun w => by
    have := congrArg (SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex 3)) w)) hG₀
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.evalAt_ofNatTrans] at this
    refine this.trans (congrArg SSet.π₀.mk ?_)
    exact congrArg (fun t => t.app (op ⦋0⦌) G) (coherentNat.postcomp_evalAt q _ w)
  have key : SSet.π₀.mk ((coherentNat.postcomp _ (endsMap X)).app (op ⦋0⦌) H) =
      SSet.π₀.mk (coherentNat.ofNatTrans
        (toPointShape (chainShape J) ≫ pairPoint X x y)) := by
    refine (Bridge.isWeakEquivalence_postcomp _ hp k₂ k₂').bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.postcomp_ofNatTrans, Category.assoc,
      pairPoint_comp]
    refine Eq.trans ?_ (π₀_pairPoint_congr hB.kanComplex_obj _
      ((hv _).trans (congrArg (SSet.mapπ₀ (q.app _)) hx))
      ((hv _).trans (congrArg (SSet.mapπ₀ (q.app _)) hy)))
    have h₁ := congrArg (SSet.mapπ₀ (coherentNat.reindex arrowIndexFunctor (moduleSubShape S) B ≫
      coherentNat.precomp ι (arrowIndexFunctor ⋙ B) ≫
        coherentNat.postcomp (chainShape J) (endsMap B))) hG₀
    refine Eq.trans ?_ (h₁.symm.trans ?_)
    · refine congrArg SSet.π₀.mk (Subtype.ext (funext fun m => funext fun σ => ?_))
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (NatTrans.congr_app hends _)).trans
        (Category.assoc _ _ _).symm)
    · refine congrArg SSet.π₀.mk (Eq.trans ?_ (congrArg coherentNat.ofNatTrans
        (Eq.trans (comp_lift _ _ _)
          ((congrArg₂ lift (shape_comp_end ι o hι G₀ 0) (shape_comp_end ι o hι G₀ 1)).trans
            (comp_lift _ _ _).symm))))
      exact (congrArg ((coherentNat.postcomp _ (endsMap B)).app (op ⦋0⦌))
        (coherentNat.precomp_ofNatTrans ι (Functor.whiskerLeft arrowIndexFunctor G₀))).trans
          (coherentNat.postcomp_ofNatTrans _ _)
  obtain ⟨D, hD⟩ := coherentNat.exists_lift_hoPullbackFunctor (endsMap X) (pairPoint X x y) k₂ H
    (coherentNat.ofNatTrans (toPointShape _))
    (key.trans (congrArg SSet.π₀.mk (coherentNat.postcomp_ofNatTrans _ _).symm))
  exact ⟨D, congrArg SSet.π₀.mk hD⟩

/-- The part of a diagram of two modules between the outer objects lifts to the arrows between
objects in the path components of its values there. -/
theorem exists_arrow_lift {X : NUpleSimplicialSpace.{0} 3} (kX : ∀ K, SSet.KanComplex (X.obj K))
    (G : CoherentMap moduleShape X) {x y : X.Obj}
    (hx : SSet.π₀.mk (cellValue G (op (zeroIndex 3)) (MonadModulesCell.outerObject 0)) = SSet.π₀.mk
      x)
    (hy : SSet.π₀.mk (cellValue G (op (zeroIndex 3)) (MonadModulesCell.outerObject 1)) = SSet.π₀.mk
      y) :
    ∃ D : CoherentMap (chainShape BarIndex) (X.homSpace x y),
      SSet.π₀.mk ((coherentNat.postcomp (chainShape BarIndex)
          (homSpaceArrow X x y)).app (op ⦋0⦌) D) =
        SSet.π₀.mk ((coherentNat.precomp barIncl (arrowIndexFunctor ⋙ X)).app (op ⦋0⦌)
          ((coherentNat.reindex arrowIndexFunctor moduleShape X).app (op ⦋0⦌) G)) :=
  exists_shape_lift barIncl MonadModulesCell.outerObject (fun _ _ _ i => by fin_cases i <;> rfl) kX
    G hx hy

end Ends

section Units

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- All unit objects of a symmetric monoidal complete 3-fold Segal space lie in one path
component, with the images of the objects over `⟨0⟩`. -/
theorem π₀_eq_unitHom_of_isUnitObj (hc : IsCompleteNFoldSegal (C.obj (1 : ℕ)))
    {u : (C.obj (1 : ℕ)).Obj} (hu : IsUnitObj C u) (e : (C.obj (0 : ℕ)).Obj) :
    SSet.π₀.mk u = SSet.π₀.mk (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) e) := by
  obtain ⟨hC, e', he⟩ := hu
  exact ((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 he).symm.trans
    (congrArg (SSet.mapπ₀ ((C.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 3))))
      (hC.π₀_mk_obj_zero_eq e' e))

/-- Homotopy coherent maps into the value at `⟨0⟩` are all homotopic. -/
theorem π₀_obj_zero_eq (hC : IsSymmetricMonoidal C) (S : NUpleSimplicialSpace.{0} 3)
    (a b : CoherentMap S (C.obj (0 : ℕ))) : SSet.π₀.mk a = SSet.π₀.mk b := by
  have hq : ∀ K, IsWeakEquivalence ((toPointShape (C.obj (0 : ℕ))).app K) := fun K => by
    have h := (hC.isWeakEquivalence_toUnit_obj_zero K).comp
      (isWeakEquivalence_of_isIso (isTerminalTensorUnit.uniqueUpToIso
        SSet.stdSimplex.isTerminalObj₀).hom)
    exact (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ :
      (toPointShape (C.obj (0 : ℕ))).app K = _) ▸ h
  refine (Bridge.isWeakEquivalence_postcomp S hq (fun K => (hC.1 (0 : ℕ)).1.kanComplex_obj 0 K.unop)
    fun _ => kanComplex_stdSimplex_zero).bijective_mapπ₀.1 (congrArg SSet.π₀.mk ?_)
  exact Subtype.ext (funext fun _ => funext fun _ =>
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

end Units

/-- The morphism `⟨1⟩ ⟶ ⟨2⟩` of Segal's category that sends `1` to `1`. -/
def firstLeg : @Quiver.Hom SegalGamma _ (1 : ℕ) (2 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun j : Fin 2 => if j = 0 then (0 : Fin 3) else 1
      map_point := if_pos rfl }

/-- The three images of `1 ↦ 1`. -/
theorem firstLeg_comp :
    firstLeg ≫ SegalGamma.segalMorphism 2 0 = 𝟙 _ ∧ firstLeg ≫ foldMorphism = 𝟙 _ ∧
      ∃ z : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ),
        firstLeg ≫ SegalGamma.segalMorphism 2 1 = z ≫ SegalGamma.unitHom (1 : ℕ) :=
  ⟨SegalGamma.hom_ext (by decide), SegalGamma.hom_ext (by decide),
    InducedCategory.homMk ⟨fun _ => (0 : Fin 1), rfl⟩, SegalGamma.hom_ext (by decide)⟩

/-- The value at a cell of a map which restricts to another up to homotopy. -/
theorem π₀_cellValue_eq {S T : Set (Fin 3)} (h : S ⊆ T) {X : NUpleSimplicialSpace.{0} 3}
    {G : CoherentMap (moduleSubShape T) X} {L : CoherentMap (moduleSubShape S) X}
    (hG : SSet.π₀.mk ((coherentNat.precomp (moduleSubShapeIncl h) X).app (op ⦋0⦌) G) =
      SSet.π₀.mk L)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) (w : (moduleCells S).obj K) :
    SSet.π₀.mk (cellValue G K ⟨w.1, fun i => h (w.2 i)⟩) = SSet.π₀.mk (cellValue L K w) := by
  have := congrArg (SSet.mapπ₀ (coherentNat.evalAt K w)) hG
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
    coherentNat.precomp_evalAt] at this
  exact this

/-- **The part between the outer objects is a bar diagram.** For a coherent map out of the two
modules with value `x` at the outer left object, whose right module is on unit objects, over a
monad in the class, every lift of the part between the outer objects is a bar diagram to a unit
object. -/
theorem isBarDiagram_of_arrowPart {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hc : IsCompleteNFoldSegal (C.obj (1 : ℕ)))
    {Alg : CoherentMap monadShape (C.obj (1 : ℕ)) → Prop}
    {α : CoherentMap monadShape (C.obj (1 : ℕ))} (hα : Alg α)
    (G : CoherentMap moduleShape (C.obj (1 : ℕ)))
    (L : CoherentMap leftModuleShape (C.obj (1 : ℕ)))
    (ν : CoherentMap rightModuleShape (C.obj (1 : ℕ)))
    (hGL : SSet.π₀.mk ((coherentNat.precomp leftModuleIncl _).app (op ⦋0⦌) G) = SSet.π₀.mk L)
    (hGR : SSet.π₀.mk ((coherentNat.precomp rightModuleIncl _).app (op ⦋0⦌) G) = SSet.π₀.mk ν)
    (hν : SSet.π₀.mk ((coherentNat.precomp monadToRightModule _).app (op ⦋0⦌) ν) = SSet.π₀.mk α)
    (hu : ∀ w : (moduleCells {0}ᶜ).obj (op (zeroIndex 3)),
      IsUnitObj C (cellValue ν (op (zeroIndex 3)) w))
    {x y : (C.obj (1 : ℕ)).Obj} (hy : IsUnitObj C y)
    (hx : ∀ w : (moduleCells Set.univ).obj (op (zeroIndex 3)), w.1.obj 0 = 0 →
      SSet.π₀.mk (cellValue G (op (zeroIndex 3)) w) = SSet.π₀.mk x)
    (D : CoherentMap (chainShape BarIndex) ((C.obj (1 : ℕ)).homSpace x y))
    (hD : SSet.π₀.mk ((coherentNat.postcomp (chainShape BarIndex)
          (homSpaceArrow (C.obj (1 : ℕ)) x y)).app (op ⦋0⦌) D) =
        SSet.π₀.mk ((coherentNat.precomp barIncl (arrowIndexFunctor ⋙ C.obj (1 : ℕ))).app (op ⦋0⦌)
          ((coherentNat.reindex arrowIndexFunctor moduleShape (C.obj (1 : ℕ))).app (op ⦋0⦌) G))) :
    IsBarDiagram C Alg x y L ν D := by
  obtain ⟨hC, e, -⟩ := id hy
  refine ⟨α, (coherentNat.postcomp rightModuleShape (C.map firstLeg)).app (op ⦋0⦌) ν, G, hα,
    ⟨hν, hu, ?_, ?_, ?_⟩, hGL, fun w hw =>
      (isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2 (hx w hw), hD⟩
  · rw [← NatTrans.comp_app_apply, ← coherentNat.postcomp_comp, ← C.map_comp, firstLeg_comp.1,
      C.map_id, coherentNat.postcomp_id]
    rfl
  · obtain ⟨z, hz⟩ := firstLeg_comp.2.2
    rw [← NatTrans.comp_app_apply, ← coherentNat.postcomp_comp, ← C.map_comp, hz, C.map_comp,
      coherentNat.postcomp_comp, NatTrans.comp_app_apply,
      π₀_constDiagram_congr (π₀_eq_unitHom_of_isUnitObj hc hy e), ← postcomp_constDiagram]
    exact congrArg (SSet.mapπ₀ (coherentNat.postcomp rightModuleShape
      (C.map (SegalGamma.unitHom (1 : ℕ))))) (π₀_obj_zero_eq hC _ _ _)
  · rw [← NatTrans.comp_app_apply, ← coherentNat.postcomp_comp, ← C.map_comp, firstLeg_comp.2.1,
      C.map_id, coherentNat.postcomp_id]
    exact hGR.symm

/-- **Bar resolutions exist.** A left module with value `x` at the outer object and a right
module on unit objects, both over the algebra `α`, glue to a diagram whose part between the outer
objects is a bar resolution between `x` and a unit object `y`. -/
theorem exists_isBarDiagram {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hc : IsCompleteNFoldSegal (C.obj (1 : ℕ)))
    {Alg : CoherentMap monadShape (C.obj (1 : ℕ)) → Prop}
    {α : CoherentMap monadShape (C.obj (1 : ℕ))} (hα : Alg α)
    (L : CoherentMap leftModuleShape (C.obj (1 : ℕ)))
    (ν : CoherentMap rightModuleShape (C.obj (1 : ℕ)))
    (hL : SSet.π₀.mk ((coherentNat.precomp monadToLeftModule _).app (op ⦋0⦌) L) = SSet.π₀.mk α)
    (hν : SSet.π₀.mk ((coherentNat.precomp monadToRightModule _).app (op ⦋0⦌) ν) = SSet.π₀.mk α)
    (hu : ∀ w : (moduleCells {0}ᶜ).obj (op (zeroIndex 3)),
      IsUnitObj C (cellValue ν (op (zeroIndex 3)) w))
    {x y : (C.obj (1 : ℕ)).Obj} (hy : IsUnitObj C y)
    (hx : ∀ w : (moduleCells {2}ᶜ).obj (op (zeroIndex 3)), w.1.obj 0 = 0 →
      IsEquivalentObj (C.obj (1 : ℕ)) (cellValue L (op (zeroIndex 3)) w) x) :
    ∃ (G : CoherentMap moduleShape (C.obj (1 : ℕ)))
      (D : CoherentMap (chainShape BarIndex) ((C.obj (1 : ℕ)).homSpace x y)),
      SSet.π₀.mk ((coherentNat.precomp leftModuleIncl _).app (op ⦋0⦌) G) = SSet.π₀.mk L ∧
      SSet.π₀.mk ((coherentNat.precomp rightModuleIncl _).app (op ⦋0⦌) G) = SSet.π₀.mk ν ∧
      SSet.π₀.mk ((coherentNat.postcomp (chainShape BarIndex)
          (homSpaceArrow (C.obj (1 : ℕ)) x y)).app (op ⦋0⦌) D) =
        SSet.π₀.mk ((coherentNat.precomp barIncl (arrowIndexFunctor ⋙ C.obj (1 : ℕ))).app (op ⦋0⦌)
          ((coherentNat.reindex arrowIndexFunctor moduleShape (C.obj (1 : ℕ))).app (op ⦋0⦌) G)) ∧
      IsBarDiagram C Alg x y L ν D := by
  have kX : ∀ K, SSet.KanComplex ((C.obj (1 : ℕ)).obj K) := fun K =>
    hc.1.1.kanComplex_obj 0 K.unop
  obtain ⟨G, hGL, hGR⟩ := exists_coherent_modules hc.1.1 kX L ν (hL.trans hν.symm)
  have hx' : ∀ w : (moduleCells Set.univ).obj (op (zeroIndex 3)), w.1.obj 0 = 0 →
      SSet.π₀.mk (cellValue G (op (zeroIndex 3)) w) = SSet.π₀.mk x := fun w hw => by
    have h2 : ∀ i, w.1.obj i ∈ ({2}ᶜ : Set (Fin 3)) := fun i => by
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
      rw [hw]
      decide
    exact (π₀_cellValue_eq (Set.subset_univ _) hGL _ ⟨w.1, h2⟩).trans
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 (hx ⟨w.1, h2⟩ hw))
  obtain ⟨hC, e, -⟩ := id hy
  have h0 : ∀ i, (MonadModulesCell.outerObject 1).1.obj i ∈ ({0}ᶜ : Set (Fin 3)) := fun i => by
    change (2 : Fin 3) ∈ _
    decide
  obtain ⟨D, hD⟩ := exists_arrow_lift kX G (hx' (MonadModulesCell.outerObject 0) rfl)
    (((π₀_cellValue_eq (Set.subset_univ _) hGR _ ⟨_, h0⟩).trans
      (π₀_eq_unitHom_of_isUnitObj hc (hu _) e)).trans (π₀_eq_unitHom_of_isUnitObj hc hy e).symm)
  exact ⟨G, D, hGL, hGR, hD, isBarDiagram_of_arrowPart hc hα G L ν hGL hGR hν hu hy hx' D hD⟩

end BarResolution

end HigherFusion
