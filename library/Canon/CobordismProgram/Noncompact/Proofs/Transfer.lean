import Canon.Bridge.Proofs.FactorizationHomology.Finality.ComponentParts
import Canon.CobordismGeneral.Values.Proofs.Reverse.Target
import Canon.CobordismLow.DimensionOne.Proofs.Evaluation
import Canon.CobordismLow.Powers.Proofs.Continuous
import Canon.CobordismProgram.Noncompact.Proofs.Invariance
import Canon.CobordismProgram.Noncompact.Proofs.ReachesSource
import Canon.CobordismProgram.Noncompact.Proofs.ReversedPoint
import Canon.CobordismProgram.Noncompact.Proofs.CoherentInvolution
import Canon.Lemmas.HigherCat.CoherentReindexEval

/-!
# The noncompact part as the continuous surfaces reaching their upper cuts

Restricting smooth families to topological simplices and reflecting the last time carries the
noncompact part of the framed bordisms to the continuous bordisms with two vectors whose
components meet their upper cuts, by weak equivalences of the levels: these are unions of
components.  So functors out of the noncompact part are coherent transformations out of that
class into the target read backwards, evaluated at the positively framed point.

## Main definitions

* `CobordismProgram.Noncompact.upperPoint`: the point in the class.
* `CobordismProgram.Noncompact.ncToUpper`: the comparison.

## Main results

* `CobordismProgram.Noncompact.exists_coreToUpper`
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat HigherBord CobordismLow
open MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.Values (revIndex revIndexInvolution revTarget reverseFamily
  reverseStructured)
open CobordismLow.DimensionTwo.Framed (framesPoint)
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismProgram.Noncompact

variable {D : FieldType 2}

/-- A simplex meets its upper cuts as soon as one of its vertices does. -/
theorem mem_upperSub_of_vertex {d : Local.Index 2} {l : ℕ} (σ : ((fieldBord D).obj d) _⦋l⦌)
    (j : Fin (l + 1))
    (h : (upperSub D).Mem (((fieldBord D).obj d).map
      (SimplexCategory.const ⦋0⦌ ⦋l⦌ j).op σ)) : (upperSub D).Mem σ := by
  refine isUpper_of_atParam (a := ⦋l⦌) σ
    (Canon.TopologicalSimplex.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ j) (stdSimplex.vertex 0)) ?_
  rw [← (Stage.fieldPullbacks D).pull_map] at h
  intro β v lo hi hle x hx
  obtain rfl : v = stdSimplex.vertex 0 := Subsingleton.elim (α := Canon.TopologicalSimplex 0) _ _
  exact h β (stdSimplex.vertex 0) lo hi hle x hx

variable (D) in
/-- The class of the upper cuts is at each index the union of components of its vertices. -/
theorem fullSubcomplex_upperSub (d : Local.Index 2) :
    ((fieldBord D).obj d).fullSubcomplex_o (fun b ↦ (upperSub D).Mem b) = (upperSub D).set d :=
  Subfunctor.ext (funext fun L ↦ Set.ext fun σ ↦
    ⟨fun h ↦ mem_upperSub_of_vertex (l := L.unop.len) σ 0 (h 0),
      fun h _ ↦ (upperSub D).mem_map _ h⟩)

/-- The two ends of an edge meet their upper cuts together. -/
theorem mem_upperSub_iff_of_edge {d : Local.Index 2} {x y : ((fieldBord D).obj d) _⦋0⦌}
    (e : SSet.Edge x y) : (upperSub D).Mem x ↔ (upperSub D).Mem y := by
  have h : ∀ j j' : Fin 2, (upperSub D).Mem (((fieldBord D).obj d).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op e.edge) → (upperSub D).Mem (((fieldBord D).obj d).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ j').op e.edge) :=
    fun j j' hj ↦ (upperSub D).mem_map _ (mem_upperSub_of_vertex e.edge j hj)
  have hx : ((fieldBord D).obj d).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge = x :=
    (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ ↦ ((fieldBord D).obj d).map θ.op e.edge)
      (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 by decide)).trans e.src_eq
  have hy : ((fieldBord D).obj d).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge = y :=
    (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ ↦ ((fieldBord D).obj d).map θ.op e.edge)
      (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 by decide)).trans e.tgt_eq
  constructor
  · intro hm
    rw [← hy]
    exact h 0 1 (hx.symm ▸ hm)
  · intro hm
    rw [← hx]
    exact h 1 0 (hy.symm ▸ hm)

/-- A weak equivalence onto bordisms with fields restricts to one from the simplices which it
sends to bordisms meeting their upper cuts onto these. -/
theorem isWeakEquivalence_toUpperSub {d : Local.Index 2} {Y B : SSet.{0}}
    {g : B ⟶ (fieldBord D).obj d} (hg : IsWeakEquivalence g) (i : Y ⟶ B)
    (hi : ∀ L, Function.Injective (i.app L))
    (hr : ∀ L b, (upperSub D).Mem (g.app L b) ↔ ∃ y, i.app L y = b)
    {f : Y ⟶ (upperSub D).toDiagram.obj d} (hf : f ≫ ((upperSub D).set d).ι = i ≫ g) :
    IsWeakEquivalence f := by
  let A : ((fieldBord D).obj d).Subcomplex :=
    ((fieldBord D).obj d).fullSubcomplex_o fun b ↦ (upperSub D).Mem b
  have hA : A = (upperSub D).set d := fullSubcomplex_upperSub D d
  have hmem : ∀ L b, g.app L b ∈ A.obj L ↔ ∃ y, i.app L y = b := fun L b ↦ by
    rw [hA]
    exact hr L b
  let e : Y ⟶ (A.preimage g : SSet.{0}) :=
    { app := fun L ↦ ↾fun y ↦ ⟨i.app L y, (hmem L _).2 ⟨y, rfl⟩⟩
      naturality := fun L L' f ↦ by
        ext y
        refine Subtype.ext ?_
        exact NatTrans.naturality_apply i f y }
  have he : IsIso e := by
    have : ∀ L, IsIso (e.app L) := fun L ↦ (isIso_iff_bijective _).2
      ⟨fun y z h ↦ hi L (congrArg Subtype.val h :),
        fun x ↦ ((hmem L x.1).1 x.2).imp fun _ h ↦ Subtype.ext h⟩
    exact NatIso.isIso_of_isIso_app _
  let j : (A : SSet.{0}) ⟶ ((upperSub D).set d : SSet.{0}) := SSet.Subcomplex.homOfLE hA.le
  have hj : IsIso j := by
    have : ∀ L, IsIso (j.app L) := fun L ↦ (isIso_iff_bijective _).2
      ⟨fun x y h ↦ Subtype.ext (congrArg Subtype.val h :),
        fun x ↦ ⟨⟨x.1, by rw [hA]; exact x.2⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have hfac : f = e ≫ A.fromPreimage g ≫ j := (cancel_mono ((upperSub D).set d).ι).1 hf
  rw [hfac]
  exact (isWeakEquivalence_of_isIso e).comp (((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.IsWeakEquivalence.fromPreimage_fullSubcomplex
      ((HigherCat.Bridge.isWeakEquivalence_iff g).2 hg) mem_upperSub_iff_of_edge)).comp
      (isWeakEquivalence_of_isIso j))

/-- Restriction to topological simplices, reflected in the last time. -/
def smoothToReversed : Functor.uncurry.obj (PBordFrGamma 2 2) ⟶
    revIndex (1 : Fin 2) ⋙ fieldBord (frameType 2 2) :=
  toContinuousBord 2 ≫ Slices.framesIso.hom ≫ frameFlip

/-- A tuple goes to a bordism meeting its upper cuts exactly when it is noncompact. -/
theorem mem_upperSub_smoothToReversed_iff {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}
    (p : ((Functor.uncurry.obj (PBordFrGamma 2 2)).obj d).obj L) :
    (upperSub (frameType 2 2)).Mem ((smoothToReversed.app d).app L p) ↔ IsNoncompactTuple p :=
  (isNoncompactTuple_iff_reflectedFamily (a := L.unop) p).symm

/-- The noncompact part, restricted and reflected. -/
def ncToReversed : Functor.uncurry.obj PBordFrNcGamma ⟶
    revIndex (1 : Fin 2) ⋙ fieldBord (frameType 2 2) :=
  Functor.uncurry.map PBordFrNcGamma.inclusion ≫ smoothToReversed

/-- The noncompact part goes to bordisms meeting their upper cuts. -/
theorem mem_upperSub_ncToReversed {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}
    (p : ((Functor.uncurry.obj PBordFrNcGamma).obj d).obj L) :
    (upperSub (frameType 2 2)).Mem (d := d) ((ncToReversed.app d).app L p) :=
  (mem_upperSub_smoothToReversed_iff (d := d)
    (((Functor.uncurry.map PBordFrNcGamma.inclusion).app d).app L p)).2 p.2

/-- **The noncompact part, compared with the bordisms meeting their upper cuts.** -/
def ncToUpper : Functor.uncurry.obj PBordFrNcGamma ⟶
    revIndex (1 : Fin 2) ⋙ (upperSub (frameType 2 2)).toDiagram where
  app d := SSet.Subcomplex.lift (B := (upperSub (frameType 2 2)).set d) (ncToReversed.app d) (by
    rintro L _ ⟨p, rfl⟩
    exact mem_upperSub_ncToReversed p)
  naturality d d' u :=
    (cancel_mono ((upperSub (frameType 2 2)).set d').ι).1 (ncToReversed.naturality u)

/-- Reflected restriction is a weak equivalence at every index. -/
theorem isWeakEquivalence_smoothToReversed_app (d : Local.Index 2) :
    IsWeakEquivalence (smoothToReversed.app d) :=
  have := isIso_frameFlip
  (isWeakEquivalence_toContinuousBord_app 2 d).comp (isWeakEquivalence_of_isIso
    ((Slices.framesIso.hom ≫ frameFlip).app d))

/-- **The comparison is a weak equivalence at every index.** -/
theorem isWeakEquivalence_ncToUpper_app (d : Local.Index 2) :
    IsWeakEquivalence (ncToUpper.app d) := by
  refine isWeakEquivalence_toUpperSub (isWeakEquivalence_smoothToReversed_app d)
    ((Functor.uncurry.map PBordFrNcGamma.inclusion).app d) (fun L p q h ↦ Subtype.ext h)
    (fun L p ↦ ?_) rfl
  exact (mem_upperSub_smoothToReversed_iff p).trans
    ⟨fun h ↦ ⟨⟨p, h⟩, rfl⟩, fun ⟨q, hq⟩ ↦ hq ▸ q.2⟩

/-- The positively framed point among the bordisms meeting their upper cuts. -/
def upperPoint : ((upperSub (frameType 2 2)).toDiagram.obj (objectIndex 2)) _⦋0⦌ :=
  ⟨framesPoint, mem_upperSub_of_eq_zero rfl _⟩

/-- The comparison sends the point into the component of the point. -/
theorem π₀_mk_ncToUpper_point :
    SSet.π₀.mk ((ncToUpper.app (objectIndex 2)).app (op ⦋0⦌) PBordFrNcGamma.point) =
      SSet.π₀.mk upperPoint := by
  have h : ((ncToUpper.app (objectIndex 2)).app (op ⦋0⦌) PBordFrNcGamma.point).1 =
      (frameFlip.app (objectIndex 2)).app (op ⦋0⦌) framesPoint := by
    refine Eq.trans ?_ (congrArg (fun t ↦ (frameFlip.app (objectIndex 2)).app (op ⦋0⦌)
      ((Slices.framesIso.hom.app (objectIndex 2)).app (op ⦋0⦌) t))
      (toContinuousBord_app_point 2))
    rfl
  let R : ((fieldBord (frameType 2 2)).obj (objectIndex 2)) ⟶
      (upperSub (frameType 2 2)).toDiagram.obj (objectIndex 2) :=
    { app := fun L ↦ ↾fun σ ↦ ⟨σ, mem_upperSub_of_eq_zero rfl σ⟩
      naturality := fun _ _ _ ↦ rfl }
  have hR := congrArg (SSet.mapπ₀ R) π₀_mk_frameFlip_framesPoint
  exact (congrArg SSet.π₀.mk (Subtype.ext h)).trans
    (((SSet.mapπ₀_mk R _).symm.trans hR).trans (SSet.mapπ₀_mk R _))

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- **Functors out of a diagram which maps by levelwise weak equivalences to another one read
backwards are coherent transformations out of that one into the target read backwards**, and
evaluation at a point is evaluation at a point in the component of its image. -/
theorem exists_coreToTarget (hC : IsSymmetricMonoidalComplete C)
    {H : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {U : Local.Diagram 2}
    (φ : Functor.uncurry.obj H ⟶ revIndex (1 : Fin 2) ⋙ U)
    (hφ : ∀ d, IsWeakEquivalence (φ.app d)) (p : NUpleSimplicialSpace.Obj (H.obj (1 : ℕ)))
    (u : (U.obj (objectIndex 2)) _⦋0⦌)
    (hu : SSet.π₀.mk ((φ.app (objectIndex 2)).app (op ⦋0⦌) p) = SSet.π₀.mk u) :
    ∃ E : (symmMonoidalFun H C).core ⟶
        coherentNat U (Functor.uncurry.obj ((revTarget (1 : Fin 2)).obj C)),
      IsWeakEquivalence E ∧ HomotopyClass.mk (symmMonoidalFun.evalObj C p) =
        HomotopyClass.mk (E ≫ coherentNat.evalAt
          (G := Functor.uncurry.obj ((revTarget (1 : Fin 2)).obj C)) (objectIndex 2) u) := by
  let G := Functor.uncurry.obj C
  let Φ := revIndex (1 : Fin 2)
  have hK : ∀ d, SSet.KanComplex (G.obj d) := fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have hto : IsWeakEquivalence (coherentNat.precomp φ G) :=
    HigherCat.Bridge.isWeakEquivalence_precomp hφ hK
  have hpt : IsWeakEquivalence (coherentNat.precomp (symmMonoidalFun.pointCell H) G) :=
    HigherCat.Bridge.isWeakEquivalence_precomp
      (fun d ↦ have := isIso_pointCell_app 2 H d
        isWeakEquivalence_of_isIso _) hK
  have := HigherCat.Bridge.kanComplex_coherentNat (Functor.uncurry.obj H) hK
  have := HigherCat.Bridge.kanComplex_coherentNat (Φ ⋙ U) hK
  obtain ⟨r, hr, hr'⟩ := hto.exists_homotopyInverse
  have hrw : IsWeakEquivalence r := isWeakEquivalence_of_homotopyInverse r _ hr' hr
  let η : U ⟶ Φ ⋙ Φ ⋙ U := Functor.whiskerRight (revIndexInvolution (1 : Fin 2)).inv U
  let back : coherentNat (Φ ⋙ U) G ⟶ coherentNat U (Φ ⋙ G) :=
    coherentNat.reindex Φ (Φ ⋙ U) G ≫ coherentNat.precomp η (Φ ⋙ G)
  have hback : IsWeakEquivalence back :=
    (CobordismProgram.isWeakEquivalence_reindex_involution (revIndexInvolution (1 : Fin 2)) _ _
      hK).comp (HigherCat.Bridge.isWeakEquivalence_precomp
        (fun d ↦ isWeakEquivalence_of_isIso _) fun _ ↦ hK _)
  have heval : back ≫ coherentNat.evalAt (F := U) (G := Φ ⋙ G) (objectIndex 2) u =
      coherentNat.evalAt (F := Φ ⋙ U) (G := G) (objectIndex 2) u := by
    rw [Category.assoc, coherentNat.precomp_evalAt,
      show (η.app (objectIndex 2)).app (op ⦋0⦌) u = u from
        congrArg (fun t ↦ t.app (op ⦋0⦌) u) (U.map_id (objectIndex 2))]
    exact coherentNat.reindex_evalAt Φ (Φ ⋙ U) G (objectIndex 2) u
  refine ⟨coherentNat.precomp (symmMonoidalFun.pointCell H) G ≫ r ≫ back,
    hpt.comp (hrw.comp hback), ?_⟩
  have h₁ : symmMonoidalFun.evalObj C p =
      coherentNat.precomp (symmMonoidalFun.pointCell H) G ≫
      coherentNat.evalAt (F := Functor.uncurry.obj H) (objectIndex 2) p := by
    refine (symmMonoidalFun.evalObj_eq C _).trans (Eq.trans ?_
      (coherentNat.precomp_evalAt (symmMonoidalFun.pointCell H) (objectIndex 2) p).symm)
    rfl
  refine (congrArg HomotopyClass.mk h₁).trans (Eq.trans ?_
    (congrArg HomotopyClass.mk (Category.assoc _ _ _).symm))
  refine HomotopyClass.mk_comp_congr_right _ ?_
  refine Eq.trans ?_ (congrArg HomotopyClass.mk
    ((congrArg (r ≫ ·) heval).symm.trans (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ (HomotopyClass.mk_comp_congr_right r
    (DimensionOne.evalAt_eq_of_π₀_mk_eq (F := Φ ⋙ U) (G := G) (objectIndex 2) hu))
  rw [← coherentNat.precomp_evalAt φ]
  refine Eq.trans ?_ (congrArg HomotopyClass.mk (Category.assoc _ _ _))
  exact (congrArg HomotopyClass.mk (Category.id_comp _)).symm.trans
    (HomotopyClass.mk_comp_congr_left hr'.symm _)

/-- **Functors out of the noncompact part are coherent transformations out of the bordisms
meeting their upper cuts into the target read backwards**, and evaluation at the point is
evaluation at the positively framed point. -/
theorem exists_coreToUpper (hC : IsSymmetricMonoidalComplete C) :
    ∃ E : (symmMonoidalFun PBordFrNcGamma C).core ⟶
        coherentNat (upperSub (frameType 2 2)).toDiagram
          (Functor.uncurry.obj ((revTarget (1 : Fin 2)).obj C)),
      IsWeakEquivalence E ∧ HomotopyClass.mk (PBordFrNcGamma.evalPoint C) =
        HomotopyClass.mk (E ≫ coherentNat.evalAt
          (G := Functor.uncurry.obj ((revTarget (1 : Fin 2)).obj C)) (objectIndex 2)
          upperPoint) :=
  exists_coreToTarget C hC ncToUpper isWeakEquivalence_ncToUpper_app
    PBordFrNcGamma.point upperPoint π₀_mk_ncToUpper_point

end CobordismProgram.Noncompact

end
