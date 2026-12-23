/-
Discs attached at a puncture and at a marked point in the reading of marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.PairValues
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachNatural
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachmentReindex
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSites

/-!
# The attachments of the reading

In the reading of a symmetric monoidal map whose value at the plane is one category, planes attach
along the collar of a puncture and at the end of the marked plane.  The pair of attachments of the
two sites has its discs in that category; its isomorphisms are natural in the object attached to.

* `FactorizationHomology.Bridge.markedInSite`, `markedOutSite`: the sites at the marked plane and
  at the punctured surface.
* `markedAttachments`: the pair; `markedAttachments_assocOut_natural` and the others.
* `isCocontinuousBilinear_markedSite`: attaching is cocontinuous and linear in each variable.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor IncreasingMap

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
  (β : Path planesMulHom.{w + 1} (crossHom plane plane ≫ planesMulHom))

/-- The site at the marked plane, where a plane attaches at the end. -/
def markedInSite (α : Path (markedDotBeside.{w + 1} ≫ dotHom) (markedMulBeside ≫ dotHom))
    (υ : Path (markedEmptyBeside.{w + 1} ≫ dotHom) (𝟙 (markedOne markedPlane)))
    (l : Path dotHom.{w + 1} dotHom) : AttachSite (planeOperations h hG β) :=
  markedSite h hG β markedPlane
    (markedEnd (Surface.planeProd IncreasingMap.squeeze IncreasingMap.id)
      (toContinuousMap_planeProd_zero (IncreasingMap.squeeze_of_nonpos le_rfl) rfl))
    (discIn attachSector) (disjoint_markedEnd_discIn _ inSeparated_attachSector)
    (fun _ hq => Or.inl ⟨ModelDisk.ofPlane 0,
      (toContinuousMap_planeProd_zero (IncreasingMap.squeeze_of_nonpos le_rfl) rfl).trans
        (Finset.mem_singleton.1 hq).symm⟩) α υ l

section Out

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

theorem outSeparated_westAttach :
    OutSeparated.{w + 1} (collarDepth.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze)
      westAttach.{w + 1} := by
  have h' := outSeparated_insPath.{w + 1} 1
  simp only [RadialDepth.mix_one, IncreasingMap.mix_one, radialPunctured_id,
    Category.comp_id] at h'
  exact h'

/-- The first of two discs attached along the collar, beside the second. -/
abbrev insBesideHom :
    markedTriple (unmarked S') plane plane ⟶ markedPair (unmarked S') plane :=
  markedAttachBesideHom (unmarked S')
    (unmarkedFunctor.map
      (radialPush hr (collarDepth.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze)))
    (unmarkedFunctor.map (westAttach ≫ punctureChart hr))
    (disjoint_radialPush_chart hr outSeparated_westAttach)
    fun _ hq => absurd hq (Finset.notMem_empty _)

/-- The site at the punctured surface, where a plane attaches along the collar. -/
def markedOutSite (α : Path (insBesideHom hr ≫ insHom hr) (besideMulHom (unmarked S') ≫ insHom hr))
    (υ : Path (addEmpty (unmarked S') (Surface.plane false) ≫ insHom hr)
      (𝟙 (markedOne (unmarked S'))))
    (l : Path (insHom hr) (insHom hr)) : AttachSite (planeOperations h hG β) :=
  markedSite h hG β (unmarked S')
    (unmarkedFunctor.map
      (radialPush hr (collarDepth.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze)))
    (unmarkedFunctor.map (westAttach ≫ punctureChart hr))
    (disjoint_radialPush_chart hr outSeparated_westAttach)
    (fun _ hq => absurd hq (Finset.notMem_empty _)) α υ l

end Out

variable {A : Pr.{w, w, w + 1} k}
  (hA : readObj (markedData 𝔾) ⟨markedOne plane.{w + 1}, trivial⟩ = single A)
  (O N : AttachSite (planeOperations h hG β))

/-- The pair of attachments of two sites, with discs in the category of the plane. -/
def markedAttachments : AttachmentPair A.carrier ((markedReading 𝔾).obj O.base)
    ((markedReading 𝔾).obj N.base) :=
  (attachmentPair O N).reindex (oneIncl hA) (oneEval hA) (eqToIso (oneEval_comp_oneIncl hA))

theorem markedAttachments_assocOut_natural {P P' : (markedReading 𝔾).obj O.base} (g : P ⟶ P')
    (a b : A.carrier) :
    ((markedAttachments h hG β hA O N).out.obj b).map
          (((markedAttachments h hG β hA O N).out.obj a).map g) ≫
        ((markedAttachments h hG β hA O N).assocOut P' a b).hom =
      ((markedAttachments h hG β hA O N).assocOut P a b).hom ≫
        ((markedAttachments h hG β hA O N).out.obj _).map g :=
  AttachmentPair.reindex_assocOut_natural (d := attachmentPair O N) _ _ _
    (fun g a b => O.assoc_natural g a b) g a b

theorem markedAttachments_assocIn_natural {m m' : (markedReading 𝔾).obj N.base} (g : m ⟶ m')
    (a b : A.carrier) :
    ((markedAttachments h hG β hA O N).into.obj b).map
          (((markedAttachments h hG β hA O N).into.obj a).map g) ≫
        ((markedAttachments h hG β hA O N).assocIn m' a b).hom =
      ((markedAttachments h hG β hA O N).assocIn m a b).hom ≫
        ((markedAttachments h hG β hA O N).into.obj _).map g :=
  AttachmentPair.reindex_assocIn_natural (d := attachmentPair O N) _ _ _
    (fun g a b => N.assoc_natural g a b) g a b

theorem markedAttachments_unitOut_natural {P P' : (markedReading 𝔾).obj O.base} (g : P ⟶ P') :
    ((markedAttachments h hG β hA O N).out.obj (markedAttachments h hG β hA O N).one).map g ≫
        ((markedAttachments h hG β hA O N).unitOut P').hom =
      ((markedAttachments h hG β hA O N).unitOut P).hom ≫ g :=
  AttachmentPair.reindex_unitOut_natural (d := attachmentPair O N) _ _ _
    (fun g => O.unit_natural g) g

theorem markedAttachments_unitIn_natural {m m' : (markedReading 𝔾).obj N.base} (g : m ⟶ m') :
    ((markedAttachments h hG β hA O N).into.obj (markedAttachments h hG β hA O N).one).map g ≫
        ((markedAttachments h hG β hA O N).unitIn m').hom =
      ((markedAttachments h hG β hA O N).unitIn m).hom ≫ g :=
  AttachmentPair.reindex_unitIn_natural (d := attachmentPair O N) _ _ _
    (fun g => N.unit_natural g) g

theorem markedAttachments_loopOut_natural {P P' : (markedReading 𝔾).obj O.base} (g : P ⟶ P')
    (a : A.carrier) :
    ((markedAttachments h hG β hA O N).out.obj a).map g ≫
        ((markedAttachments h hG β hA O N).loopOut P' a).hom =
      ((markedAttachments h hG β hA O N).loopOut P a).hom ≫
        ((markedAttachments h hG β hA O N).out.obj a).map g :=
  AttachmentPair.reindex_loopOut_natural (d := attachmentPair O N) _ _ _
    (fun g a => O.loop_natural g a) g a

theorem markedAttachments_loopIn_natural {m m' : (markedReading 𝔾).obj N.base} (g : m ⟶ m')
    (a : A.carrier) :
    ((markedAttachments h hG β hA O N).into.obj a).map g ≫
        ((markedAttachments h hG β hA O N).loopIn m' a).hom =
      ((markedAttachments h hG β hA O N).loopIn m a).hom ≫
        ((markedAttachments h hG β hA O N).into.obj a).map g :=
  AttachmentPair.reindex_loopIn_natural (d := attachmentPair O N) _ _ _
    (fun g a => N.loop_natural g a) g a

include h in
theorem index_pairTo_ne_none {X Z : MarkedPointSurface.{w + 1}} {B : MarkedPointSurface.{w + 1}}
    (f : X ⟶ Z) (g : B ⟶ Z) (hd hc)
    (l : Fin (readObj (markedData 𝔾) ⟨markedPair X B, trivial⟩).1) :
    PrOp.Fam.Hom.index (readHom (markedData 𝔾) (X := ⟨markedPair X B, trivial⟩)
      (Y := ⟨markedOne Z, trivial⟩) (pairTo f g hd hc)) l ≠ none := fun hl => by
  have e := index_markedData h (X := ⟨markedPair X B, trivial⟩) (Y := ⟨markedOne Z, trivial⟩)
    (pairTo f g hd hc) (Fin.cast (card_markedData h ⟨markedPair X B, trivial⟩) l)
  have key : ∀ i : Fin 2, some (0 : Fin 1) =
      OperadicNerve.Fam.Hom.index (pairTo f g hd hc).1 i := fun i => by fin_cases i <;> rfl
  exact Option.some_ne_none _ ((key _).trans (e.symm.trans (congrArg (Option.map _) hl)))

/-- Making pairs and carrying them, moved along functors on the two sides. -/
def flipCurryIso {X Y Z W P Q : Type*} [Category X] [Category Y] [Category Z]
    [Category W] [Category P] [Category Q] (one : Q ⥤ Y) (I : P ⥤ X) (J : Z ⥤ P) (V : X × Y ⥤ W)
    (G : W ⥤ Z) :
    one ⋙ (Functor.curry.obj (V ⋙ G)).flip ⋙ (Functor.whiskeringLeft P X Z).obj I ⋙
        (Functor.whiskeringRight P Z P).obj J ≅
      (Functor.curry.obj ((I.prod one ⋙ V) ⋙ G ⋙ J)).flip :=
  NatIso.ofComponents (fun q => NatIso.ofComponents (fun p => Iso.refl _)
    fun f => by simp) fun g => by ext p; simp

/-- Attaching at a site to one category is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_markedSite (X : MarkedPointSurface.{w + 1}) (f : X ⟶ X)
    (g : plane ⟶ X) (hd hc α υ l) {P : Pr.{w, w, w + 1} k}
    (hX : readObj (markedData 𝔾) ⟨markedOne X, trivial⟩ = single P) :
    Canon.IsCocontinuousBilinear k
      (oneIncl hA ⋙ (markedSite h hG β X f g hd hc α υ l).act ⋙
        (Functor.whiskeringLeft P.carrier _ _).obj (oneIncl hX) ⋙
          (Functor.whiskeringRight P.carrier _ _).obj (oneEval hX) :
        A.carrier ⥤ P.carrier ⥤ P.carrier) := by
  let Y : {_X : coveringClass.{w + 1}.Wide // True} := ⟨markedPair X plane, trivial⟩
  have hn : (readObj (markedData 𝔾) Y).1 = 2 := card_markedData h Y
  have hi : ∀ (i : Fin 2) (l : Fin (readObj (markedData 𝔾) Y).1),
      PrOp.Fam.Hom.index (readHom (markedData 𝔾) (Y := memberSingle Y i) (inertTo Y.1 i)) l ≠
        none ↔ Fin.cast hn l = i := fun i l =>
    (index_readHom_inertTo h Y i l).trans
      ⟨fun e => Fin.ext (congrArg Fin.val e :), fun e => Fin.ext (congrArg Fin.val e :)⟩
  let f₀ := readHom (markedData 𝔾) (X := Y) (Y := ⟨markedOne X, trivial⟩)
    (inertTo Y.1 (0 : Fin 2))
  let f₁ := readHom (markedData 𝔾) (X := Y) (Y := ⟨markedOne plane, trivial⟩)
    (inertTo Y.1 (1 : Fin 2))
  have : ((Hom.functor f₀).prod' (Hom.functor f₁)).IsEquivalence :=
    isEquivalence_pairPicks h hG X plane
  have key := isCocontinuousBilinear_pairs hX hA (f₀ := f₀) (f₁ := f₁)
    (isUniversalHom_inertTo hG Y (0 : Fin 2)) (isUniversalHom_inertTo hG Y (1 : Fin 2)) hn (hi 0)
    (hi 1) (index_pairTo_ne_none h f g hd hc)
    (CategoryTheory.Equivalence.mk (oneIncl hX) (oneEval hX)
      (eqToIso (oneIncl_comp_oneEval hX).symm)
      (eqToIso (oneEval_comp_oneIncl hX))) rfl (oneIncl hA)
    (by
      rw [oneIncl_comp_oneEval]
      exact ⟨inferInstance, inferInstance, inferInstance⟩)
  let i := flipCurryIso (oneIncl hA) (oneIncl hX) (oneEval hX)
    ((Hom.functor f₀).prod' (Hom.functor f₁)).inv
    (Hom.functor (readHom (markedData 𝔾) (X := Y) (Y := ⟨markedOne X, trivial⟩)
      (pairTo f g hd hc)))
  have conv : Canon.IsCocontinuousBilinear k (oneIncl hA ⋙ (Functor.curry.obj
      (((Hom.functor f₀).prod' (Hom.functor f₁)).inv ⋙
        Hom.functor (readHom (markedData 𝔾) (X := Y) (Y := ⟨markedOne X, trivial⟩)
          (pairTo f g hd hc)))).flip ⋙
        (Functor.whiskeringLeft P.carrier _ _).obj (oneIncl hX) ⋙
          (Functor.whiskeringRight P.carrier _ _).obj (oneEval hX)) :=
    ⟨fun a => isCocontinuousLinear_of_iso (i.app a).symm (key.1 a), fun p =>
      isCocontinuousLinear_of_iso (((flipFunctor _ _ _).mapIso i).app p).symm (key.2 p)⟩
  have e : (markedSite h hG β X f g hd hc α υ l).act = (Functor.curry.obj
      (((Hom.functor f₀).prod' (Hom.functor f₁)).inv ⋙
        Hom.functor (readHom (markedData 𝔾) (X := Y) (Y := ⟨markedOne X, trivial⟩)
          (pairTo f g hd hc)))).flip := by
    rfl
  exact (congrArg (fun T => Canon.IsCocontinuousBilinear k (oneIncl hA ⋙ T ⋙
    (Functor.whiskeringLeft P.carrier _ _).obj (oneIncl hX) ⋙
      (Functor.whiskeringRight P.carrier _ _).obj (oneEval hX))) e).mpr conv

end FactorizationHomology.Bridge

end
