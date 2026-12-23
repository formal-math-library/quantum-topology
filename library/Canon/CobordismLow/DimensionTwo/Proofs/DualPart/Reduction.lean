import Canon.Bordism.Higher.PointEvaluation
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.CoherentLift
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualizablePart
import Canon.CobordismLow.DimensionTwo.Proofs.FullyDualizableValue

/-!
# From targets with duals to all targets

Every framed field theory takes its values in the largest part with duals of its target, so
theories in the target are theories in that part. If evaluation at the point is a weak equivalence
for targets with duals, it is one onto the fully dualizable objects for every target.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_equivalence_fullyDualizableCore`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord
  CobordismLow.DualLink

namespace CobordismLow.DimensionTwo.DualPart

/-- **Fully dualizable objects from targets with duals.** If evaluation at the point is a weak
equivalence for the targets with duals, it factors through a weak equivalence onto the fully
dualizable objects for every target. -/
theorem exists_equivalence_fullyDualizableCore
    (h2 : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2, IsSymmetricMonoidalComplete C →
      HasDuals C → IsWeakEquivalence (PBordFrGamma.evalPoint 2 C))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (hC : IsSymmetricMonoidalComplete C) :
    ∃ φ : (symmMonoidalFun (PBordFrGamma 2 2) C).core ⟶ (fullyDualizableCore C hC : SSet.{0}),
      φ ≫ (fullyDualizableCore C hC).ι = PBordFrGamma.evalPoint 2 C ∧ IsWeakEquivalence φ := by
  obtain ⟨D, ι, hι, hD, hd, hobj, hland⟩ := exists_dualPart hC
  let P := CategoryTheory.Prod.snd SegalGamma (Fin 2 → SimplexCategory)ᵒᵖ
  let post : (symmMonoidalFun (PBordFrGamma 2 2) D).core ⟶
      (symmMonoidalFun (PBordFrGamma 2 2) C).core :=
    coherentNat.postcomp (Functor.uncurry.obj (PBordFrGamma 2 2) ⊗
      (P ⋙ (NUpleSimplicialSpace.cell.{0} 2).obj (zeroIndex 2))) (Functor.uncurry.map ι)
  have hpost : IsIso post := by
    refine isIso_postcomp (fun d => hι d.1 d.2) fun Z d x => ?_
    obtain ⟨B, F, hB, hBd, hv⟩ := exists_hasDualCells_value (n := 1) C hC Z
    have kB : ∀ m K, SSet.KanComplex ((B.obj m).obj K) := fun m K =>
      (hB.1 m).1.kanComplex_obj 0 K.unop
    obtain ⟨m, K⟩ := d
    obtain ⟨p, ⟨c⟩⟩ := x
    obtain ⟨f, rfl⟩ := Quot.mk_surjective c
    obtain rfl : f = toZero K.unop := hom_zeroIndex_ext _ _
    obtain ⟨b, hb⟩ := hv m K p
    exact ((hι m K).mem_range_of_π₀_eq hb).1 (hland B F hB (hBd.hasDuals kB) m K b)
  let ι₀ : (D.obj (1 : ℕ)).core ⟶ (C.obj (1 : ℕ)).core := (ι.app (1 : ℕ)).app (op (zeroIndex 2))
  have hle : SSet.Subcomplex.range ι₀ ≤ fullyDualizableCore C hC := by
    rintro Δ _ ⟨z, rfl⟩ v
    exact (hobj _).1 ⟨(D.obj (1 : ℕ)).core.map v.op z, NatTrans.naturality_apply ι₀ v.op z⟩
  let j : (D.obj (1 : ℕ)).core ⟶ (fullyDualizableCore C hC : SSet.{0}) :=
    SSet.Subcomplex.lift ι₀ hle
  have hj : IsComponentInclusion j := by
    refine ⟨fun l a b h => (hι _ _).injective l (congrArg Subtype.val h), fun s v h => ?_⟩
    obtain ⟨a, ha⟩ := h
    obtain ⟨c, hc⟩ := (hι (1 : ℕ) _).mem_range s.1 v ⟨a, congrArg Subtype.val ha⟩
    exact ⟨c, Subtype.ext hc⟩
  have : IsIso j := hj.isIso fun x => by
    have h := x.2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at h
    obtain ⟨a, ha⟩ := (hobj x.1).2 h
    exact ⟨a, Subtype.ext ha⟩
  have hsquare : PBordFrGamma.evalPoint 2 D ≫ ι₀ = post ≫ PBordFrGamma.evalPoint 2 C := by
    rw [PBordFrGamma.evalPoint, PBordFrGamma.evalPoint, symmMonoidalFun.evalObj_eq,
      symmMonoidalFun.evalObj_eq]
    exact (coherentNat.postcomp_evalAt (Functor.uncurry.map ι) _ _).symm
  refine ⟨inv post ≫ PBordFrGamma.evalPoint 2 D ≫ j, ?_,
    (isWeakEquivalence_of_isIso _).comp ((h2 D hD hd).comp (isWeakEquivalence_of_isIso j))⟩
  rw [Category.assoc, Category.assoc, SSet.Subcomplex.lift_ι, IsIso.inv_comp_eq, hsquare]

end CobordismLow.DimensionTwo.DualPart
