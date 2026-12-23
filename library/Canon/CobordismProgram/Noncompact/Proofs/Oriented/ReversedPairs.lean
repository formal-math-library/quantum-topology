import Canon.CobordismGeneral.Values.Proofs.Reverse.Target
import Canon.CobordismProgram.Noncompact.Proofs.CoherentInvolution
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CapPullback
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.LabelFreeFaces

/-!
# Theories read backwards as pairs

The noncompact part is compared with surfaces read backwards in the last direction.  Reading
backwards keeps the proper faces of a 2-cell, so theories on the reversed orbits of minima are
pairs of a theory on the reversed orbits without critical points and values on the 2-cell over the
orbit space, for the square whose faces are those of the shape of a 2-morphism with unital sides.

## Main definitions

* `CobordismProgram.Oriented.back U G`: transformations out of `U` read backwards.
* `CobordismProgram.Oriented.revCellIso`, `revBoundaryIso`: the 2-cell and its boundary read
  backwards.
* `CobordismProgram.Oriented.revCapOrbits`, `revCapBoundary`: the caps in the reversed orbits.

## Main results

* `CobordismProgram.Oriented.isWeakEquivalence_lift_reversedPairs`: theories are pairs.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Canon Canon.Bordism HigherCat
open HigherBord HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.Generation (noCriticalSub noCriticalSub_le minimumSub)
open CobordismLow.Local (Index unitIndex Sub boundary part corep)
open CobordismGeneral.Values (revIndex revIndexInvolution revTarget revIndex_map_revIndex_map
  isSymmetricMonoidalComplete_revTarget revMap)

noncomputable section

namespace CobordismProgram.Oriented

/-- Reading the last direction backwards. -/
abbrev backIndex : Index 2 ⥤ Index 2 := revIndex (1 : Fin 2)

section Back

variable {U U' : Index 2 ⥤ SSet.{0}}

/-- Transformations out of a diagram read backwards, as transformations into the target read
backwards. -/
def back (U G : Index 2 ⥤ SSet.{0}) :
    coherentNat (backIndex ⋙ U) G ⟶ coherentNat U (backIndex ⋙ G) :=
  coherentNat.reindex backIndex (backIndex ⋙ U) G ≫
    coherentNat.precomp (Functor.whiskerRight (revIndexInvolution (1 : Fin 2)).inv U) _

/-- Reading backwards is a weak equivalence into Kan levels. -/
theorem isWeakEquivalence_back (U : Index 2 ⥤ SSet.{0}) {G : Index 2 ⥤ SSet.{0}}
    (hG : ∀ d, SSet.KanComplex (G.obj d)) : HigherCat.IsWeakEquivalence (back U G) :=
  (CobordismProgram.isWeakEquivalence_reindex_involution
      (revIndexInvolution (1 : Fin 2)) _ _ hG).comp
    (Bridge.isWeakEquivalence_precomp (fun _ ↦ isWeakEquivalence_of_isIso _) fun _ ↦ hG _)

/-- Reading backwards is natural in the diagram. -/
theorem precomp_back (f : U' ⟶ U) (G : Index 2 ⥤ SSet.{0}) :
    coherentNat.precomp (Functor.whiskerLeft backIndex f) G ≫ back U' G =
      back U G ≫ coherentNat.precomp f (backIndex ⋙ G) := by
  rw [back, back, ← Category.assoc, coherentNat.precomp_reindex, Category.assoc, Category.assoc,
    ← coherentNat.precomp_comp, ← coherentNat.precomp_comp]
  congr 2
  ext d : 2
  exact f.naturality _

end Back

section Comparison

/-- A pair of maps is a weak equivalence onto the pairs as soon as an equivalent pair is one. -/
theorem isWeakEquivalence_lift_of_comparison {Z Z' A A' B B' S S' : SSet.{0}}
    [SSet.KanComplex A] [SSet.KanComplex A'] [SSet.KanComplex S] [SSet.KanComplex S']
    {f : A ⟶ S} {p : B ⟶ S} {f' : A' ⟶ S'} {p' : B' ⟶ S'} [Fibration p] [Fibration p']
    {z : Z ⟶ Z'} {a : A ⟶ A'} {b : B ⟶ B'} {s : S ⟶ S'}
    (w₁ : f ≫ s = a ≫ f') (w₂ : p ≫ s = b ≫ p')
    {u : Z ⟶ A} {v : Z ⟶ B} (w : u ≫ f = v ≫ p)
    {u' : Z' ⟶ A'} {v' : Z' ⟶ B'} (w' : u' ≫ f' = v' ≫ p')
    (hu : u ≫ a = z ≫ u') (hv : v ≫ b = z ≫ v')
    (hz : HigherCat.IsWeakEquivalence z) (ha : HigherCat.IsWeakEquivalence a)
    (hb : HigherCat.IsWeakEquivalence b) (hs : HigherCat.IsWeakEquivalence s)
    (h : HigherCat.IsWeakEquivalence (pullback.lift u' v' w')) :
    HigherCat.IsWeakEquivalence (pullback.lift u v w) := by
  let μ := (pullbackSymmetry f p).hom ≫ pullback.map p f p' f' b a s w₂ w₁
  have hμ : HigherCat.IsWeakEquivalence μ :=
    (isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1
      (Canon.IsWeakEquivalence.pullback_map w₂ w₁ ((Bridge.isWeakEquivalence_iff _).2 hb)
        ((Bridge.isWeakEquivalence_iff _).2 ha) ((Bridge.isWeakEquivalence_iff _).2 hs)))
  refine hμ.of_comp_right ?_
  rw [show pullback.lift u v w ≫ μ =
    z ≫ pullback.lift u' v' w' ≫ (pullbackSymmetry f' p').hom from ?_]
  · exact hz.comp (h.comp (isWeakEquivalence_of_isIso _))
  · refine pullback.hom_ext ?_ ?_ <;>
      simp only [μ, pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd,
        pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, hu, hv]

variable {U V W R W' R' : Index 2 ⥤ SSet.{0}}

/-- Restriction along identified diagrams, then reading backwards. -/
theorem precomp_iso_back (e : R' ≅ backIndex ⋙ R) (y : R ⟶ V) (G : Index 2 ⥤ SSet.{0}) :
    coherentNat.precomp (e.hom ≫ Functor.whiskerLeft backIndex y) G ≫
        coherentNat.precomp e.inv G ≫ back R G =
      back V G ≫ coherentNat.precomp y (backIndex ⋙ G) := by
  rw [← Category.assoc, ← coherentNat.precomp_comp, Iso.inv_hom_id_assoc, precomp_back]

/-- **Pairs read backwards**: when transformations out of `V` into targets read backwards are
pairs of their restrictions along `x` and `y`, those out of `V` read backwards are pairs. -/
theorem isWeakEquivalence_lift_of_back {x : U ⟶ V} {c : W ⟶ U} {y : R ⟶ V} {i : W ⟶ R}
    [∀ d, Mono (i.app d)] (eW : W' ≅ backIndex ⋙ W) (eR : R' ≅ backIndex ⋙ R) {i' : W' ⟶ R'}
    [∀ d, Mono (i'.app d)] (hi : i' ≫ eR.hom = eW.hom ≫ Functor.whiskerLeft backIndex i)
    {G : Index 2 ⥤ SSet.{0}} (hG : ∀ d, SSet.KanComplex (G.obj d))
    (w' : coherentNat.precomp x (backIndex ⋙ G) ≫ coherentNat.precomp c _ =
      coherentNat.precomp y _ ≫ coherentNat.precomp i _)
    (h : HigherCat.IsWeakEquivalence (pullback.lift _ _ w'))
    (w : coherentNat.precomp (Functor.whiskerLeft backIndex x) G ≫
        coherentNat.precomp (eW.hom ≫ Functor.whiskerLeft backIndex c) _ =
      coherentNat.precomp (eR.hom ≫ Functor.whiskerLeft backIndex y) _ ≫
        coherentNat.precomp i' _) :
    HigherCat.IsWeakEquivalence (pullback.lift _ _ w) := by
  have := fun X ↦ Bridge.kanComplex_coherentNat X hG
  have := fun X ↦ Bridge.kanComplex_coherentNat (G := backIndex ⋙ G) X fun _ ↦ hG _
  have := coherentNat.fibration_precomp_of_mono i (G := backIndex ⋙ G) fun _ ↦ hG _
  have := coherentNat.fibration_precomp_of_mono i' hG
  refine isWeakEquivalence_lift_of_comparison (z := back V G) (a := back U G)
    (b := coherentNat.precomp eR.inv G ≫ back R G)
    (s := coherentNat.precomp eW.inv G ≫ back W G)
    (precomp_iso_back eW c G) ?_ w w' (precomp_back x G) (precomp_iso_back eR y G)
    (isWeakEquivalence_back _ hG) (isWeakEquivalence_back _ hG) ?_ ?_ h
  · have e : eW.inv ≫ i' = Functor.whiskerLeft backIndex i ≫ eR.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hi, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [← Category.assoc, ← coherentNat.precomp_comp, e, coherentNat.precomp_comp, Category.assoc,
      Category.assoc, precomp_back]
  · exact (Bridge.isWeakEquivalence_precomp (fun _ ↦ isWeakEquivalence_of_isIso _) hG).comp
      (isWeakEquivalence_back _ hG)
  · exact (Bridge.isWeakEquivalence_precomp (fun _ ↦ isWeakEquivalence_of_isIso _) hG).comp
      (isWeakEquivalence_back _ hG)

end Comparison

section Cell

/-- Reading backwards keeps the maps through a side or without the label. -/
theorem map_backIndex_mem {d : Index 2} {f : cellTop ⟶ d}
    (h : f ∈ (sideMaps ⊔ emptyMaps).obj d) :
    (show cellTop ⟶ d from backIndex.map f) ∈ (sideMaps ⊔ emptyMaps).obj d := by
  have key : ∀ v : Fin 2, (∀ j, (f.2.unop 1).toOrderHom j = v) →
      ∀ j, ((revMap (1 : Fin 2) f.2.unop) 1).toOrderHom j = Fin.rev v := fun v hv j ↦ by
    show ((revMap (1 : Fin 2) f.2.unop) 1).toOrderHom j = _
    simp only [CobordismGeneral.Values.revMap_self]
    exact congrArg Fin.rev (hv _)
  rcases h with ((h | h) | (h | h)) | h
  · exact Or.inl (Or.inl (Or.inr ⟨fun v hv j ↦ by cases hv; exact key 0 (h.1 0 rfl) j,
      (fun _ e ↦ nomatch e)⟩))
  · exact Or.inl (Or.inl (Or.inl ⟨fun v hv j ↦ by cases hv; exact key 1 (h.1 1 rfl) j,
      (fun _ e ↦ nomatch e)⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨(fun _ e ↦ nomatch e), fun v hv j ↦ h.2 v hv j⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨(fun _ e ↦ nomatch e), fun v hv j ↦ h.2 v hv j⟩))
  · exact Or.inr h

/-- The maps out of a 2-cell, read backwards. -/
def revCellIso : (⊤ : Subfunctor cellMaps).toFunctor ⋙ discrete ≅
    backIndex ⋙ corep (Index.mk 1 unitIndex) :=
  NatIso.ofComponents
    (fun d ↦ NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun x ↦ cellTopIso.inv ≫ (show cellTop ⟶ d from backIndex.map x.1)
        invFun := fun u ↦ ⟨backIndex.map (cellTopIso.hom ≫ u), trivial⟩
        left_inv := fun x ↦ Subtype.ext
          ((congrArg (fun u ↦ backIndex.map u) (Iso.hom_inv_id_assoc cellTopIso _)).trans
            (revIndex_map_revIndex_map (1 : Fin 2) x.1))
        right_inv := fun u ↦ (congrArg (cellTopIso.inv ≫ ·)
          (revIndex_map_revIndex_map (1 : Fin 2) (cellTopIso.hom ≫ u))).trans
            (Iso.inv_hom_id_assoc _ _) })
      fun _ ↦ rfl)
    fun {_ _} a ↦ NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      (congrArg (cellTopIso.inv ≫ ·) (backIndex.map_comp x.1 a)).trans
        (Category.assoc _ _ _).symm)

/-- The sides and the maps without the label, read backwards: the proper faces. -/
def revBoundaryIso : (sideMaps ⊔ emptyMaps).toFunctor ⋙ discrete ≅
    backIndex ⋙ (part (boundary 1 unitIndex)).toDiagram :=
  NatIso.ofComponents
    (fun d ↦ NatIso.ofComponents (fun _ ↦ Equiv.toIso
      { toFun := fun x ↦ ⟨cellTopIso.inv ≫ (show cellTop ⟶ d from backIndex.map x.1),
          (mem_sup_iff_face_mem_boundary _).1 (map_backIndex_mem x.2)⟩
        invFun := fun u ↦ ⟨backIndex.map (cellTopIso.hom ≫ u.1),
          map_backIndex_mem ((mem_sup_iff_face_mem_boundary _).2
            (Eq.subst (motive := fun g ↦ Local.face g ∈ boundary 1 unitIndex)
              (Iso.inv_hom_id_assoc cellTopIso u.1).symm u.2))⟩
        left_inv := fun x ↦ Subtype.ext
          ((congrArg (fun u ↦ backIndex.map u) (Iso.hom_inv_id_assoc cellTopIso _)).trans
            (revIndex_map_revIndex_map (1 : Fin 2) x.1))
        right_inv := fun u ↦ Subtype.ext ((congrArg (cellTopIso.inv ≫ ·)
          (revIndex_map_revIndex_map (1 : Fin 2) (cellTopIso.hom ≫ u.1))).trans
            (Iso.inv_hom_id_assoc _ _)) })
      fun _ ↦ rfl)
    fun {_ _} a ↦ NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      Subtype.ext ((congrArg (cellTopIso.inv ≫ ·) (backIndex.map_comp x.1 a)).trans
        (Category.assoc _ _ _).symm))

end Cell

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  noCriticalModObj noCriticalIsModHom minimumModObj minimumIsModHom rotNoCriticalModObj
  rotNoCriticalIsModHom rotMinimumModObj rotMinimumIsModHom paramModObj isModHom_param_map
  isModHom_param_whiskerRight isModHom_cellMap_capCells rotFrameModObj isModHom_noCriticalToMinimum
  isModHom_capBoundaryCells isModHom_minimumCapCells

variable {P : SSet.{0}} [ModObj (extComplex SO₂) P] [IsModHom (extComplex SO₂) (𝟙 P)]
  (h : P ⟶ frameParams 2) [IsModHom (extComplex SO₂) h]

/-- The boundary of the caps in the reversed orbits without critical points. -/
def revCapBoundary :
    ((sideMaps ⊔ emptyMaps).toFunctor ⋙ discrete) ⋙
        tensorRight (orbitSSet (extComplex SO₂) P) ⟶
      backIndex ⋙ PairOrbit.diagram (extComplex SO₂) noCriticalSub.toDiagram P :=
  Functor.whiskerRight revBoundaryIso.hom (tensorRight _) ≫
    Functor.whiskerLeft backIndex (capBoundaryOrbits h)

/-- The caps in the reversed orbits of minima. -/
def revCapOrbits :
    ((⊤ : Subfunctor cellMaps).toFunctor ⋙ discrete) ⋙
        tensorRight (orbitSSet (extComplex SO₂) P) ⟶
      backIndex ⋙ PairOrbit.diagram (extComplex SO₂) minimumSub.toDiagram P :=
  Functor.whiskerRight revCellIso.hom (tensorRight _) ≫
    Functor.whiskerLeft backIndex (capOrbits h)

/-- The boundary of the caps is that of the cell. -/
theorem revCapBoundary_regularOrbits :
    revCapBoundary h ≫ Functor.whiskerLeft backIndex (regularOrbits P) =
      Functor.whiskerRight (Functor.whiskerRight (Subfunctor.homOfLe le_top) discrete)
        (tensorRight (orbitSSet (extComplex SO₂) P)) ≫ revCapOrbits h := by
  ext d L ⟨x, u⟩
  induction u using Quot.ind with
  | _ p => rfl

/-- The orbits without critical points are part of those with minima only. -/
instance mono_regularOrbits_app (d : Index 2) : Mono ((regularOrbits P).app d) := by
  have : ∀ L, Mono (((regularOrbits P).app d).app L) := fun L ↦ by
    refine (mono_iff_injective _).2 fun z w e ↦ ?_
    induction z using Quot.ind with
    | _ z =>
      induction w using Quot.ind with
      | _ w =>
        obtain ⟨g, hg⟩ := PairOrbit.rel_of_mk_eq (G := extComplex SO₂)
          (F := minimumSub.toDiagram) (S := P)
          (z := ((((Sub.homOfLE noCriticalSub_le).app d).app L z.1), z.2))
          (w := ((((Sub.homOfLE noCriticalSub_le).app d).app L w.1), w.2)) e
        refine Quot.sound ⟨g, Prod.ext ?_ (congrArg (fun v ↦ v.2) hg :)⟩
        exact Subtype.ext (congrArg (fun v ↦ v.1.1) hg :)
  exact NatTrans.mono_of_mono_app _

/-- The reversed orbits without critical points are part of those with minima only. -/
instance mono_whiskerLeft_regularOrbits_app (d : Index 2) :
    Mono ((Functor.whiskerLeft backIndex (regularOrbits P)).app d) :=
  mono_regularOrbits_app (P := P) (backIndex.obj d)

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Theories read backwards are pairs.** -/
theorem isWeakEquivalence_lift_reversedPairs [SSet.KanComplex (orbitSSet (extComplex SO₂) P)]
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c), Function.Injective
      fun g : (extComplex SO₂).obj c ↦ smulApp (extComplex SO₂) P g p)
    (hC : IsSymmetricMonoidalComplete C)
    (hw : coherentNat.precomp (Functor.whiskerLeft backIndex (regularOrbits P))
          (Functor.uncurry.obj C) ≫ coherentNat.precomp (revCapBoundary h) _ =
      coherentNat.precomp (revCapOrbits h) (Functor.uncurry.obj C) ≫
        coherentNat.precomp (Functor.whiskerRight
          (Functor.whiskerRight (Subfunctor.homOfLe le_top) discrete)
          (tensorRight (orbitSSet (extComplex SO₂) P))) _) :
    HigherCat.IsWeakEquivalence (pullback.lift _ _ hw) := by
  let K := orbitSSet (extComplex SO₂) P
  let ι' := Functor.whiskerRight (Functor.whiskerRight (Subfunctor.homOfLe
    (le_top : sideMaps ⊔ emptyMaps ≤ ⊤)) discrete) (tensorRight K)
  let eB := Functor.isoWhiskerRight revBoundaryIso (tensorRight K)
  let eT := Functor.isoWhiskerRight revCellIso (tensorRight K)
  have := Local.mono_whiskerRight (part (boundary 1 unitIndex)).ι K
  have : ∀ d, Mono (ι'.app d) := fun d ↦
    (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (mono_iff_injective _).2 fun x y e ↦
      Prod.ext (Subtype.ext (congrArg (fun v ↦ v.1.1) e :)) (congrArg Prod.snd e :)
  have hi : ι' ≫ eT.hom = eB.hom ≫ Functor.whiskerLeft backIndex
      (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight K)) := by
    ext d L z
    rfl
  have hC' := Local.isTarget_of_isSymmetricMonoidalComplete
    (isSymmetricMonoidalComplete_revTarget (i := (1 : Fin 2)) hC)
  have hG := (Local.isTarget_of_isSymmetricMonoidalComplete hC).kan
  have hp := isWeakEquivalence_capPairsMap h hfree hC'
  have hB : revCapBoundary h = eB.hom ≫ Functor.whiskerLeft backIndex (capBoundaryOrbits h) :=
    rfl
  have hT : revCapOrbits h = eT.hom ≫ Functor.whiskerLeft backIndex (capOrbits h) := rfl
  revert hw
  rw [hB, hT]
  intro hw
  refine isWeakEquivalence_lift_of_back (x := regularOrbits P) (c := capBoundaryOrbits h)
    (y := capOrbits h) (i := Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight K))
    (i' := ι') eB eT hi (G := Functor.uncurry.obj C) hG ?_ ?_ hw
  · rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, capBoundaryOrbits_regularOrbits]
  · exact hp

end CobordismProgram.Oriented
