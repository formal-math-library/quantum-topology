/-
Colimits of strict bar diagrams in the fibrant model of a fusion tensor cocomplete space.
-/
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.ArrowEnds
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.AdjunctionArrows
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.Replacement
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.NonzeroTransfer
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.BarComposites
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.CrossingTriple
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.DiagramComposition
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.DiagramSpace
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.TipEvaluation

/-!
# Colimits of strict bar diagrams

Levelwise weak equivalences of complete 2-fold Segal spaces carry colimits to colimits and reflect
them. Hence, when bar diagrams over a class of algebras have colimits in the arrows of a space,
so have the strict bar diagrams over a strict adjunction with such an algebra as monad in the
injectively fibrant model, between objects of any components.

## Main results

* `HigherFusion.SplitColimits.exists_isColimitOf_postcomp_iff`: colimits along levelwise weak
  equivalences.
* `HigherFusion.SplitColimits.exists_colimit_arrowsLift`: colimits of strict bar diagrams.
-/

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open HigherFusion.BarResolution
open TensorCat.TCPresentation (homSpaceArrow)

namespace HigherFusion.SplitColimits

open AdjunctionCells (one)

section Levelwise

variable {J J' Y Z : NUpleSimplicialSpace.{0} 2} {f : Y ⟶ Z}

/-- Homotopic cocones are colimit cocones together. -/
theorem isColimitCocone_iff_of_π₀ (hY : IsCompleteNFoldSegal Y) (i : J ⟶ J')
    {c c' : CoherentMap J' Y} (h : SSet.π₀.mk c = SSet.π₀.mk c') :
    IsColimitCocone i c ↔ IsColimitCocone i c' :=
  forall_congr' fun _ => isDwyerKanEquivalence_homSpaceMap_iff_of_π₀
    (@isDwyerKanEquivalence_iff_of_levelwise 1) _ (isNFoldSegal_coherentHom hY J')
    (isNFoldSegal_coherentHom hY J) (π₀_mk_functorObj h) rfl

variable (hY : IsCompleteNFoldSegal Y) (hZ : IsCompleteNFoldSegal Z)
  (hf : ∀ K, IsWeakEquivalence (f.app K))
include hY hZ hf

/-- **A levelwise weak equivalence carries colimit cocones to colimit cocones and reflects
them.** -/
theorem isColimitCocone_postcomp_iff (i : J ⟶ J') (c : CoherentMap J' Y) :
    IsColimitCocone i c ↔
      IsColimitCocone i ((coherentNat.postcomp J' f).app (op ⦋0⦌) c) := by
  let F : ∀ S, coherentHom (𝟭 _) S Y ⟶ coherentHom (𝟭 _) S Z :=
    fun S => coherentHom.map (𝟭 _) rfl (𝟙 S) f
  have hF : ∀ S K, (F S).app K = coherentNat.postcomp _ f := fun S K =>
    (coherentHom_map_app_eq (𝟙 S) f K).trans (by
      rw [MonoidalCategory.id_whiskerRight, coherentNat.precomp_id, Category.id_comp]; rfl)
  have hFWE : ∀ S K, IsWeakEquivalence ((F S).app K) := fun S K => (hF S K).symm ▸
    Bridge.isWeakEquivalence_postcomp _ hf (fun L => hY.2.1 L.unop) fun L => hZ.2.1 L.unop
  have hobj : ∀ S D, objMap (F S) (functorObj D) =
      functorObj ((coherentNat.postcomp S f).app (op ⦋0⦌) D) := fun S D =>
    (objMap_coherentHom_map _ _ D).trans (by rw [coherentNat.precomp_id]; rfl)
  let r : coherentHom (𝟭 _) J' Y ⟶ coherentHom (𝟭 _) J Y := coherentHom.map (𝟭 _) rfl i (𝟙 Y)
  let r' : coherentHom (𝟭 _) J' Z ⟶ coherentHom (𝟭 _) J Z := coherentHom.map (𝟭 _) rfl i (𝟙 Z)
  have w : r ≫ F J = F J' ≫ r' := by
    refine NatTrans.ext (funext fun K => ?_)
    rw [NatTrans.comp_app, NatTrans.comp_app, hF, hF]
    dsimp only [r, r']
    rw [coherentHom_map_app_eq, coherentHom_map_app_eq, coherentNat.postcomp_id,
      coherentNat.postcomp_id, Category.comp_id, Category.comp_id]
    exact coherentNat.precomp_postcomp _ _
  have hw : ∀ D, objMap (F J) (objMap r (functorObj D)) =
      objMap r' (functorObj ((coherentNat.postcomp J' f).app (op ⦋0⦌) D)) := fun D =>
    (congrArg (fun t : _ ⟶ _ => objMap t (functorObj D)) w).trans
      (congrArg (objMap r') (hobj J' D))
  have key : ∀ q : Y.Obj,
      IsDwyerKanEquivalence (homSpaceMap r (functorObj c) (functorObj (constDiagram J' Y q))) ↔
        IsDwyerKanEquivalence (homSpaceMap r'
          (functorObj ((coherentNat.postcomp J' f).app (op ⦋0⦌) c))
          (functorObj (constDiagram J' Z (objMap f q)))) := fun q =>
    isDwyerKanEquivalence_homSpaceMapOfEq_iff_of (@isDwyerKanEquivalence_iff_of_levelwise 1) w
      (isNFoldSegal_coherentHom hY J') (isNFoldSegal_coherentHom hY J)
      (isNFoldSegal_coherentHom hZ J') (isNFoldSegal_coherentHom hZ J) (hFWE J') (hFWE J)
      rfl rfl (hobj J' c) ((hobj J' _).trans (congrArg functorObj (postcomp_constDiagram f q)))
      (hw c) ((hw _).trans (congrArg (fun t => objMap r' (functorObj t))
        (postcomp_constDiagram f q))) rfl rfl
  refine ⟨fun h q' => ?_, fun h q => (key q).2 (h _)⟩
  obtain ⟨x, hx⟩ := (hf (op (zeroIndex 2))).bijective_mapπ₀.2 (SSet.π₀.mk q')
  obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective x
  rw [SSet.mapπ₀_mk] at hx
  exact (isDwyerKanEquivalence_homSpaceMap_iff_of_π₀ (@isDwyerKanEquivalence_iff_of_levelwise 1) r'
    (isNFoldSegal_coherentHom hZ J') (isNFoldSegal_coherentHom hZ J) rfl
    (π₀_mk_functorObj (π₀_constDiagram_congr hx))).1 ((key q).1 (h q))

/-- **A levelwise weak equivalence keeps and reflects the existence of a colimit.** -/
theorem exists_isColimitOf_postcomp_iff (i : J ⟶ J') (D : CoherentMap J Y) :
    (∃ c, IsColimitOf i D c) ↔
      ∃ c, IsColimitOf i ((coherentNat.postcomp J f).app (op ⦋0⦌) D) c := by
  have hS : ∀ S, IsWeakEquivalence (coherentNat.postcomp S f) := fun S =>
    Bridge.isWeakEquivalence_postcomp S hf (fun L => hY.2.1 L.unop) fun L => hZ.2.1 L.unop
  have hres : ∀ c : CoherentMap J' Y,
      (coherentNat.postcomp J f).app (op ⦋0⦌) ((coherentNat.precomp i Y).app (op ⦋0⦌) c) =
        (coherentNat.precomp i Z).app (op ⦋0⦌) ((coherentNat.postcomp J' f).app (op ⦋0⦌) c) :=
    fun c => ConcreteCategory.congr_hom
      (NatTrans.congr_app (coherentNat.precomp_postcomp i f) (op ⦋0⦌)) c
  constructor
  · rintro ⟨c, hc, hc'⟩
    refine ⟨_, ?_, (isColimitCocone_postcomp_iff hY hZ hf i c).1 hc'⟩
    rw [← hres]
    exact congrArg (SSet.mapπ₀ (coherentNat.postcomp J f)) hc
  · rintro ⟨c', hc, hc'⟩
    obtain ⟨x, hx⟩ := (hS J').bijective_mapπ₀.2 (SSet.π₀.mk c')
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective x
    rw [SSet.mapπ₀_mk] at hx
    refine ⟨c, (hS J).bijective_mapπ₀.1 ?_,
      (isColimitCocone_postcomp_iff hY hZ hf i c).2 ((isColimitCocone_iff_of_π₀ hZ i hx).2 hc')⟩
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hres]
    exact (congrArg (SSet.mapπ₀ (coherentNat.precomp i Z)) hx).trans hc

end Levelwise

section Ends

/-- Maps with a common section, one of them a levelwise weak equivalence, agree on classes of
coherent maps. -/
theorem π₀_postcomp_eq_of_section {n : ℕ} {S P A : NUpleSimplicialSpace.{0} n} {e e' : P ⟶ A}
    (s : A ⟶ P) (hs : s ≫ e = 𝟙 A) (hs' : s ≫ e' = 𝟙 A)
    (he : ∀ K, IsWeakEquivalence (e.app K)) (kP : ∀ K, SSet.KanComplex (P.obj K))
    (kA : ∀ K, SSet.KanComplex (A.obj K)) (a : CoherentMap S P) :
    SSet.π₀.mk ((coherentNat.postcomp S e).app (op ⦋0⦌) a) =
      SSet.π₀.mk ((coherentNat.postcomp S e').app (op ⦋0⦌) a) := by
  have h : ∀ (g : P ⟶ A), s ≫ g = 𝟙 A → ∀ b, (coherentNat.postcomp S g).app (op ⦋0⦌)
      ((coherentNat.postcomp S s).app (op ⦋0⦌) b) = b := fun g hg b => by
    rw [← NatTrans.comp_app_apply, ← coherentNat.postcomp_comp, hg, coherentNat.postcomp_id]
    rfl
  have ha : SSet.π₀.mk ((coherentNat.postcomp S s).app (op ⦋0⦌)
      ((coherentNat.postcomp S e).app (op ⦋0⦌) a)) = SSet.π₀.mk a := by
    refine (Bridge.isWeakEquivalence_postcomp S he kP kA).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, h e hs]
  exact (congrArg SSet.π₀.mk (h e' hs' _).symm).trans
    (congrArg (SSet.mapπ₀ (coherentNat.postcomp S e')) ha)

variable {X : NUpleSimplicialSpace.{0} 3}

/-- **Moving ends.** Along paths of objects a diagram of arrows comes from one with the same
diagram of arrows up to homotopy, and has a colimit when that one has. -/
theorem exists_moved_diagram (hX : IsCompleteNFoldSegal X) {x x' y y' : X.Obj}
    (hx : SSet.π₀.mk x = SSet.π₀.mk x') (hy : SSet.π₀.mk y = SSet.π₀.mk y')
    {J J' : NUpleSimplicialSpace.{0} 2} (i : J ⟶ J') (D : CoherentMap J (X.homSpace x' y')) :
    ∃ D₀ : CoherentMap J (X.homSpace x y),
      SSet.π₀.mk ((coherentNat.postcomp J (homSpaceArrow X x y)).app (op ⦋0⦌) D₀) =
        SSet.π₀.mk ((coherentNat.postcomp J (homSpaceArrow X x' y')).app (op ⦋0⦌) D) ∧
      ((∃ c, IsColimitOf i D₀ c) → ∃ c, IsColimitOf i D c) := by
  have kX := hX.2.1
  let P : NUpleSimplicialSpace.{0} 3 := X ⋙ ihom Δ[1]
  let e : Fin 2 → (P ⟶ X) := fun j =>
    { app := fun K => pathSpace.ev (X.obj K) j
      naturality := fun _ _ φ => pathSpace.map_ev (X.map φ) j }
  let s : X ⟶ P :=
    { app := fun K => pathSpace.const (X.obj K)
      naturality := fun _ _ φ => (pathSpace.const_map (X.map φ)).symm }
  have kP : ∀ K, SSet.KanComplex (P.obj K) := fun K => by
    have := kX K.unop
    exact kanComplex_pathSpace _
  have he : ∀ j K, IsWeakEquivalence ((e j).app K) := fun j K => by
    have := kX K.unop
    exact isWeakEquivalence_pathSpace_ev _ j
  have hP : IsCompleteNFoldSegal P :=
    (isCompleteNFoldSegal_iff_of_levelwise (e 0) kP (fun K => kX K.unop) (he 0)).2 hX
  have hγ : ∀ a a' : X.Obj, SSet.π₀.mk a = SSet.π₀.mk a' →
      ∃ γ : P.Obj, objMap (e 0) γ = a ∧ objMap (e 1) γ = a' := fun a a' h => by
    have := kX (zeroIndex 3)
    obtain ⟨c, h₀, h₁⟩ :=
      (pathSpace.exists_hom_iff_nonempty_edge a a').2 (nonempty_edge_of_π₀_mk_eq _ h)
    exact ⟨SSet.yonedaEquiv c,
      (SSet.yonedaEquiv_comp c _).symm.trans
        ((congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const a)),
      (SSet.yonedaEquiv_comp c _).symm.trans
        ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const a'))⟩
  obtain ⟨γ, hγ₀, hγ₁⟩ := hγ x x' hx
  obtain ⟨δ, hδ₀, hδ₁⟩ := hγ y y' hy
  let m : P.homSpace γ δ ⟶ X.homSpace x y := homSpaceMapOfEq (e 0) hγ₀ hδ₀
  let m' : P.homSpace γ δ ⟶ X.homSpace x' y' := homSpaceMapOfEq (e 1) hγ₁ hδ₁
  have hm : ∀ K, IsWeakEquivalence (m.app K) :=
    isWeakEquivalence_homSpaceMapOfEq_app _ hγ₀ hδ₀ kP (fun K => kX K.unop) (he 0)
  have hm' : ∀ K, IsWeakEquivalence (m'.app K) :=
    isWeakEquivalence_homSpaceMapOfEq_app _ hγ₁ hδ₁ kP (fun K => kX K.unop) (he 1)
  have hPγ := isCompleteNFoldSegal_homSpace hP γ δ
  obtain ⟨t, ht⟩ := (Bridge.isWeakEquivalence_postcomp J hm' (fun K => hPγ.2.1 K.unop)
    fun K => (isCompleteNFoldSegal_homSpace hX x' y').2.1 K.unop).bijective_mapπ₀.2 (SSet.π₀.mk D)
  obtain ⟨D₁, rfl⟩ := SSet.π₀.mk_surjective t
  rw [SSet.mapπ₀_mk] at ht
  refine ⟨(coherentNat.postcomp J m).app (op ⦋0⦌) D₁, ?_, fun h => ?_⟩
  · have harr : ∀ (g : P ⟶ X) {a b : X.Obj} (ha : objMap g γ = a) (hb : objMap g δ = b),
        (coherentNat.postcomp J (homSpaceArrow X a b)).app (op ⦋0⦌)
            ((coherentNat.postcomp J (homSpaceMapOfEq g ha hb)).app (op ⦋0⦌) D₁) =
          (coherentNat.postcomp J ((curryMap g).app (op ⦋1⦌))).app (op ⦋0⦌)
            ((coherentNat.postcomp J (homSpaceArrow P γ δ)).app (op ⦋0⦌) D₁) :=
      fun g {a b} ha hb => by
        rw [← NatTrans.comp_app_apply, ← coherentNat.postcomp_comp,
          homSpaceMapOfEq_comp_homSpaceArrow, coherentNat.postcomp_comp, NatTrans.comp_app_apply]
    refine Eq.trans ?_ (congrArg (SSet.mapπ₀ (coherentNat.postcomp J (homSpaceArrow X x' y'))) ht)
    rw [SSet.mapπ₀_mk, harr, harr]
    exact π₀_postcomp_eq_of_section (e := (curryMap (e 0)).app (op ⦋1⦌))
      (e' := (curryMap (e 1)).app (op ⦋1⦌)) ((curryMap s).app (op ⦋1⦌))
      (NatTrans.ext (funext fun _ => pathSpace.const_ev _ 0))
      (NatTrans.ext (funext fun _ => pathSpace.const_ev _ 1))
      (fun _ => he 0 _) (fun _ => kP _) (fun _ => kX _) _
  · obtain ⟨c, hc, hc'⟩ := (exists_isColimitOf_postcomp_iff hPγ
      (isCompleteNFoldSegal_homSpace hX x' y') hm' i D₁).1
      ((exists_isColimitOf_postcomp_iff hPγ (isCompleteNFoldSegal_homSpace hX x y) hm i D₁).2 h)
    exact ⟨c, hc.trans ht, hc'⟩

end Ends

section Values

/-- The object `1` of the monad is the object `1` of the adjunction. -/
theorem ofMonad_eq_one (w : MonadModulesCell 0 0) (h : ∀ i, w.obj i = 1) :
    (MonadModulesCell.ofMonad w h : adjunctionShape.Obj) = one := by
  have ho : (MonadModulesCell.ofMonad w h).obj = FreeAdjunctionCell.obj one := funext fun i => by
    fin_cases i
    exact h 0
  have hl : ∀ (v : FreeAdjunctionCell 0 0), (∀ i, v.obj i = 1) → ∀ r i j hij, v.len r i j hij = 0 :=
    fun v hv r i j hij => by
      obtain rfl := Subsingleton.elim (α := Fin 1) i j
      exact (v.len_self r i).trans (if_neg (by simp [hv]))
  have h₁ : ∀ i, FreeAdjunctionCell.obj one i = 1 := fun i => (congrFun ho i).symm.trans (h i)
  refine FreeAdjunctionCell.ext_of_val ho ?_ fun r s hrs i j hij x y _ =>
    Fin.elim0 (Fin.cast (hl (MonadModulesCell.ofMonad w h) h r i j hij) x)
  funext r i j hij
  exact (hl (MonadModulesCell.ofMonad w h) h r i j hij).trans (hl one h₁ r i j hij).symm

/-- The image of a value of a coherent map with a strict representative. -/
theorem π₀_objMap_cellValue {S : Set (Fin 3)} {Y Z : NUpleSimplicialSpace.{0} 3} {q : Y ⟶ Z}
    {G : CoherentMap (moduleSubShape S) Y} {ρ : moduleSubShape S ⟶ Z}
    (hG : SSet.π₀.mk ((coherentNat.postcomp (moduleSubShape S) q).app (op ⦋0⦌) G) =
      SSet.π₀.mk (coherentNat.ofNatTrans ρ))
    (w : (moduleCells S).obj (op (zeroIndex 3))) :
    SSet.π₀.mk (objMap q (cellValue G (op (zeroIndex 3)) w)) =
      SSet.π₀.mk ((ρ.app (op (zeroIndex 3))).app (op ⦋0⦌) w) := by
  have h := congrArg (SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex 3)) w)) hG
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, coherentNat.postcomp_evalAt,
    coherentNat.evalAt_ofNatTrans] at h
  exact h

/-- Objects with one constant diagram on an inhabited shape are equal. -/
theorem eq_of_toPointShape_comp_eq {X : NUpleSimplicialSpace.{0} 3}
    {W : NUpleSimplicialSpace.{0} 2} (σ : (W.obj (op (zeroIndex 2))) _⦋0⦌) {a b : X.Obj}
    (h : toPointShape W ≫ X.objPoint a = toPointShape W ≫ X.objPoint b) : a = b :=
  ArrowEnds.eq_of_objPoint_eq (congrArg SSet.const
    ((const_app_vertex _ _).symm.trans
      ((congrArg (fun t : _ ⟶ _ => (t.app (op (zeroIndex 2))).app (op ⦋0⦌) σ) h).trans
        (const_app_vertex _ _))))

end Values

/-- **Strict bar diagrams have colimits.** In the fibrant model, the diagram of a strict map out
of the two modules over the monad of a strict adjunction that models an algebra of the class has a
colimit, if the bar diagrams over the class have colimits. -/
theorem exists_colimit_arrowsLift {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hc : IsCompleteNFoldSegal (C.obj (1 : ℕ)))
    {Alg : CoherentMap monadShape (C.obj (1 : ℕ)) → Prop}
    (hbar : ∀ (x y : (C.obj (1 : ℕ)).Obj) (M : CoherentMap leftModuleShape (C.obj (1 : ℕ)))
      (N : CoherentMap rightModuleShape (C.obj (1 : ℕ)))
      (D : CoherentMap _ ((C.obj (1 : ℕ)).homSpace x y)),
      IsBarDiagram C Alg x y M N D → ∃ c, IsColimitOf barConeIncl D c)
    {α : CoherentMap monadShape (C.obj (1 : ℕ))} (hα : Alg α)
    (a : adjunctionShape ⟶ fibrantModel (C.obj (1 : ℕ)))
    (hαa : SSet.π₀.mk ((coherentNat.postcomp monadShape
        (toFibrantModel (C.obj (1 : ℕ)))).app (op ⦋0⦌) α) =
      SSet.π₀.mk (coherentNat.ofNatTrans (monadToAdjunction ≫ a)))
    {z u : (fibrantModel (C.obj (1 : ℕ))).Obj} (hu : objMap a one = u)
    {u₀ : (C.obj (1 : ℕ)).Obj} (hu₀ : IsUnitObj C u₀)
    (huu : SSet.π₀.mk (objMap (toFibrantModel (C.obj (1 : ℕ))) u₀) = SSet.π₀.mk u)
    (GR : moduleShape ⟶ fibrantModel (C.obj (1 : ℕ)))
    (hGm : monadToRightModule ≫ rightModuleIncl ≫ GR = monadToAdjunction ≫ a)
    (hGt : targetObject (Set.mem_univ 2) GR = u)
    (h : HasEnds (barIncl ≫ Functor.whiskerLeft arrowIndexFunctor GR) z u) :
    ∃ c, IsColimitOf barConeIncl (coherentNat.ofNatTrans (arrowsLift _ h)) c := by
  let Y := C.obj (1 : ℕ)
  let q := toFibrantModel Y
  let K := chainShape BarIndex
  have hB := isInjectivelyFibrant_fibrantModel hc
  have hX := isCompleteNFoldSegal_fibrantModel hc
  have hq := isWeakEquivalence_toFibrantModel Y
  have hq₀ : Function.Bijective (SSet.mapπ₀ (q.app (op (zeroIndex 3)))) :=
    (hq _).bijective_mapπ₀
  obtain ⟨t, ht⟩ := (Bridge.isWeakEquivalence_postcomp moduleShape hq (fun L => hc.2.1 L.unop)
    hB.kanComplex_obj).bijective_mapπ₀.2 (SSet.π₀.mk (coherentNat.ofNatTrans GR))
  obtain ⟨G, rfl⟩ := SSet.π₀.mk_surjective t
  rw [SSet.mapπ₀_mk] at ht
  have hν : SSet.π₀.mk ((coherentNat.precomp monadToRightModule _).app (op ⦋0⦌)
      ((coherentNat.precomp rightModuleIncl Y).app (op ⦋0⦌) G)) = SSet.π₀.mk α :=
    π₀_mk_eq_of_postcomp_eq hc ((π₀_mk_precomp_eq monadToRightModule _
      (π₀_mk_precomp_eq rightModuleIncl G ht.symm)).symm.trans
        ((congrArg (fun t => SSet.π₀.mk (coherentNat.ofNatTrans t)) hGm).trans hαa.symm))
  -- the values at the outer objects
  obtain ⟨t, htz⟩ := hq₀.2 (SSet.π₀.mk z)
  obtain ⟨x₀, rfl⟩ := SSet.π₀.mk_surjective t
  rw [SSet.mapπ₀_mk] at htz
  have hz : ∀ w : (moduleCells Set.univ).obj (op (zeroIndex 3)), w.1.obj 0 = 0 →
      (GR.app (op (zeroIndex 3))).app (op ⦋0⦌) w = z := fun w hw => by
    obtain rfl : w = MonadModulesCell.outerObject 0 :=
      Subtype.ext (MonadModulesCell.eq_of_obj_eq _ _
      (funext fun i => by fin_cases i; exact hw))
    exact eq_of_toPointShape_comp_eq zeroChain
      ((shape_comp_end barIncl MonadModulesCell.outerObject (fun _ _ _ i => by fin_cases i <;> rfl)
        GR 0).symm.trans (hasEnds_iff.1 h).1)
  have hxG : ∀ w : (moduleCells Set.univ).obj (op (zeroIndex 3)), w.1.obj 0 = 0 →
      SSet.π₀.mk (cellValue G (op (zeroIndex 3)) w) = SSet.π₀.mk x₀ := fun w hw =>
    hq₀.1 ((π₀_objMap_cellValue ht w).trans
      ((congrArg SSet.π₀.mk (hz w hw)).trans htz.symm))
  have hval : ∀ w : (moduleCells {0}ᶜ).obj (op (zeroIndex 3)),
      (GR.app (op (zeroIndex 3))).app (op ⦋0⦌) ⟨w.1, fun _ => trivial⟩ = u := fun w => by
    by_cases h2 : w.1.obj 0 = 2
    · refine Eq.trans (congrArg _ (Subtype.ext ?_)) hGt
      exact MonadModulesCell.eq_of_obj_eq _ _ (funext fun i => by fin_cases i; exact h2)
    · have h0 : w.1.obj 0 ≠ 0 := w.2 0
      have h1 : ∀ i, w.1.obj i = 1 := fun i => by
        fin_cases i
        change w.1.obj 0 = 1
        revert h2 h0
        generalize w.1.obj 0 = o
        revert o
        decide
      refine Eq.trans ?_ ((congrArg (objMap a) (ofMonad_eq_one w.1 h1)).trans hu)
      exact congrArg (fun t : monadShape ⟶ _ => objMap t (⟨w.1, h1⟩ : monadShape.Obj)) hGm
  have hν₀ : ∀ w : (moduleCells {0}ᶜ).obj (op (zeroIndex 3)), IsUnitObj C (cellValue
      ((coherentNat.precomp rightModuleIncl Y).app (op ⦋0⦌) G) (op (zeroIndex 3)) w) :=
    fun w => by
      obtain ⟨hC, e, he⟩ := id hu₀
      refine ⟨hC, e, (isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2
        (((isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).1 he).trans (hq₀.1 ?_))⟩
      exact huu.trans ((congrArg SSet.π₀.mk (hval w)).symm.trans
        (π₀_objMap_cellValue (π₀_mk_precomp_eq rightModuleIncl G ht.symm).symm w).symm)
  -- a diagram of arrows between the chosen objects
  obtain ⟨D', hD', hcolim⟩ := exists_moved_diagram hX htz huu barConeIncl
    (coherentNat.ofNatTrans (arrowsLift _ h))
  let m := homSpaceMap q x₀ u₀
  have hm : ∀ L, IsWeakEquivalence (m.app L) :=
    isWeakEquivalence_homSpaceMapOfEq_app q rfl rfl (fun L => hc.2.1 L.unop) hB.kanComplex_obj hq
  obtain ⟨t, htD⟩ := (Bridge.isWeakEquivalence_postcomp K hm
    (fun L => (isCompleteNFoldSegal_homSpace hc x₀ u₀).2.1 L.unop)
    fun L => (isCompleteNFoldSegal_homSpace hX _ _).2.1 L.unop).bijective_mapπ₀.2 (SSet.π₀.mk D')
  obtain ⟨D, rfl⟩ := SSet.π₀.mk_surjective t
  rw [SSet.mapπ₀_mk] at htD
  have hD : SSet.π₀.mk ((coherentNat.postcomp K (homSpaceArrow Y x₀ u₀)).app (op ⦋0⦌) D) =
      SSet.π₀.mk ((coherentNat.precomp barIncl (arrowIndexFunctor ⋙ Y)).app (op ⦋0⦌)
        ((coherentNat.reindex arrowIndexFunctor moduleShape Y).app (op ⦋0⦌) G)) := by
    have hGR : (coherentNat.reindex arrowIndexFunctor moduleShape (fibrantModel Y)).app (op ⦋0⦌)
        (coherentNat.ofNatTrans GR) =
          coherentNat.ofNatTrans (Functor.whiskerLeft arrowIndexFunctor GR) := rfl
    refine (Bridge.isWeakEquivalence_postcomp K (β := (curryMap q).app (op ⦋1⦌)) (fun L => hq _)
      (fun L => hc.2.1 _) (fun L => hB.kanComplex_obj _)).bijective_mapπ₀.1 ?_
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
    have hGq : SSet.π₀.mk ((coherentNat.postcomp K ((curryMap q).app (op ⦋1⦌))).app (op ⦋0⦌)
        ((coherentNat.precomp barIncl (arrowIndexFunctor ⋙ Y)).app (op ⦋0⦌)
          ((coherentNat.reindex arrowIndexFunctor moduleShape Y).app (op ⦋0⦌) G))) =
        SSet.π₀.mk (coherentNat.ofNatTrans
          (barIncl ≫ Functor.whiskerLeft arrowIndexFunctor GR)) := by
      refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ (coherentNat.reindex arrowIndexFunctor moduleShape
        (fibrantModel Y) ≫ coherentNat.precomp barIncl _)) ht).trans
          ((SSet.mapπ₀_mk _ _).trans ?_))
      · rfl
      · exact congrArg SSet.π₀.mk ((congrArg ((coherentNat.precomp barIncl _).app (op ⦋0⦌))
          hGR).trans (coherentNat.precomp_ofNatTrans _ _))
    have hF : (coherentNat.postcomp K (homSpaceArrow (fibrantModel Y) z u)).app (op ⦋0⦌)
        (coherentNat.ofNatTrans (arrowsLift _ h)) =
          coherentNat.ofNatTrans (barIncl ≫ Functor.whiskerLeft arrowIndexFunctor GR) :=
      (coherentNat.postcomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans
        (NatTrans.ext (funext fun L => hoPullback.lift_fst (congrArg (fun a => a.app L) h))))
    refine Eq.trans ?_ (((congrArg (SSet.mapπ₀ (coherentNat.postcomp K
      (homSpaceArrow (fibrantModel Y) _ _))) htD).trans hD').trans
        ((congrArg SSet.π₀.mk hF).trans hGq.symm))
    rw [SSet.mapπ₀_mk]
    exact congrArg (fun t : _ ⟶ _ => SSet.π₀.mk ((coherentNat.postcomp K t).app (op ⦋0⦌) D))
      (homSpaceMapOfEq_comp_homSpaceArrow q rfl rfl).symm
  obtain ⟨c, hc₁, hc₂⟩ := (exists_isColimitOf_postcomp_iff (isCompleteNFoldSegal_homSpace hc _ _)
    (isCompleteNFoldSegal_homSpace hX _ _) hm barConeIncl D).1
      (hbar x₀ u₀ _ _ D (isBarDiagram_of_arrowPart hc hα G _ _ rfl rfl hν hν₀ hu₀ hxG D hD))
  exact hcolim ⟨c, hc₁.trans htD, hc₂⟩

end HigherFusion.SplitColimits

end
