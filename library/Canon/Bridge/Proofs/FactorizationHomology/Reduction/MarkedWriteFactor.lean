/-
Cocones glued from models, written on the unions of marked discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Assemble
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.GluingModels
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedFusedCocone

/-!
# Writing a glued cocone on the unions of marked discs

Models over a marked surface with functors of several variables out of their values glue to a
cocone on the first-marked families whose legs at the maps which use every member are functors
of several variables.  It is thus one of unions of marked discs, to which universality applies.

* `Bridge.isUnaryLeg_map_comp`: a morphism that uses every member before a leg gives a leg.
* `Bridge.exists_writtenCocone`: the cocone on the unions of marked discs of glued models.
-/

universe w wι

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor PrTensor PrTensor.PrOp.Fam MarkedPointSurface

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k} {T : Pr.{w, w, w + 1} k}

/-- A morphism that uses every member before a leg gives a leg. -/
theorem isUnaryLeg_map_comp (h𝔾 : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
    {X Y : {_X : coveringClass.{w + 1}.Wide // True}} (a : X.1 ⟶ Y.1)
    (ha : ∀ i, OperadicNerve.Fam.Hom.index a.1 i ≠ none)
    {G : (markedReading 𝔾).obj Y ⥤ (PrOp.Fam.single T).total} (hG : IsUnaryLeg 𝔾 T Y G) :
    IsUnaryLeg 𝔾 T X (((markedReading 𝔾).map X Y).obj ⟨a⟩ ⋙ G) := by
  obtain ⟨h, hi, rfl⟩ := hG
  refine ⟨readHom (markedData 𝔾) a ≫ h, fun i => ?_, rfl⟩
  exact ((congrFun ((PrOp.Fam.indexFunctor k).map_comp (readHom (markedData 𝔾) a) h) i).trans
    (congrArg (Option.bind _) (funext hi))).trans (congrFun (index_readHom_bind h𝔾 a ha) i)

variable {ι : Type wι} [LinearOrder ι] {M : CoveredSurface.{w + 1}}
  {hId : ∀ X Y : coveringClass.{w + 1}.Wide, Continuous fun f : X ⟶ Y => (𝟭 _).map f}
  (G : (markedReading 𝔾).GluingModels IsFirstMarkedFamily (coveredSingle.obj M)
    (PrOp.Fam.single T).total ι)

/-- **The written cocone**: the glued cocone of models with legs of several variables is filled
by every functor that fills one cocone on the unions of marked discs, with legs of several
variables. -/
theorem exists_writtenCocone (h𝔾 : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
    (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾) {q : M.marked.surface}
    (hq : M.marked.marks = {q}) (cover : ∀ D, DeformationCover (G.mem D))
    (hleg : ∀ i, IsUnaryLeg 𝔾 T (G.one i) (G.leg i)) :
    ∃ H : (coveredReading 𝔾).PathCocone M (PrOp.Fam.single T).total,
      (∀ D f, IsUnaryLeg 𝔾 T (comapObj coveredSingle (fun _ _ => trivial) D)
        (H.cocone.leg D f)) ∧
      ∀ Φ : (markedReading 𝔾).obj ⟨coveredSingle.obj M, trivial⟩ ⥤ (PrOp.Fam.single T).total,
        Nonempty ((coveredTaut 𝔾 M).postcomp Φ ≅ H) →
          Nonempty (PathCocone.postcompCocone (PathCocone.comapCocone (𝟭 _) hId
            (fun _ _ => trivial)
              ((markedReading 𝔾).tautSliceCocone ⟨coveredSingle.obj M, trivial⟩)) Φ ≅
            (G.localCocones (h₀ := fun _ _ => trivial) hId cover).pathCocone.cocone) := by
  refine exists_fusedCocone h𝔾 hG hq _ fun X f hf => ?_
  let p := (cover X).pick f
  let a : X.1 ⟶ (G.one p.idx).1 := G.lift ⟨p.pt, p.mem⟩
  refine isUnaryLeg_map_comp h𝔾 (X := ⟨X.1, trivial⟩) (Y := G.one p.idx) a (fun j hj => ?_)
    (hleg p.idx)
  have hp : OperadicNerve.Fam.Hom.index p.pt.1 j = some (0 : Fin 1) :=
    (congrFun (FamClass.index_eq_of_path ((cover X).pickPath f)) j).symm.trans (hf j)
  have hpt : (a ≫ G.incl p.idx).1 = p.pt.1 := congrArg Subtype.val (G.lift_comp ⟨p.pt, p.mem⟩)
  exact Option.some_ne_none _ ((((congrArg (fun F => Fam.Hom.index F j) hpt).trans hp).symm.trans
    (Fam.Hom.index_comp a.1 (G.incl p.idx).1 j)).trans
    (congrArg (Option.bind · (Fam.Hom.index (G.incl p.idx).1)) hj))

end FactorizationHomology.Bridge

end
