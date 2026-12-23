/-
The cap read on the corner and on the standard disc.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscPairs
import Canon.FusionFieldTheory.Proofs.Rotation.FamilyFibres

/-!
# The cap of a theory on the corner and on the disc

The square of the cap and the standard disc lie in families of squares over contractible spaces
of parameters, so every theory takes them to squares in one component. In particular the square
of a point of the fibre over a theory without colours, read on the standard disc, is in the
component of the square of its cap.

* `FusionFieldTheory.π₀_mk_precomp_insertParam_eq`: values at two parameters.
* `FusionFieldTheory.TwoDim.π₀_mk_capSquare_eq`: the cap and the disc have one class.
* `FusionFieldTheory.TwoDim.π₀_mk_discFibreEvaluation_fst`: for the points of the fibre.
* `FusionFieldTheory.TwoDim.nonempty_cellTransport_capSquare`: relative to the boundaries.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite HigherCat
  Canon.Bordism CobordismLow
open CobordismLow.Local (Index Sub unitIndex part corep boundary insertParam cornerVertices
  pairCorner faceMap)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions directionSimplices forgetLast regularSub)
open CobordismGeneral.Values (planeCap)
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory

/-- **Values at two parameters** in a contractible space lie in one component. -/
theorem π₀_mk_precomp_insertParam_eq {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : Local.IsTarget C) {B T : Local.Diagram n} {S : SSet.{0}}
    (hS : Canon.IsContractibleSSet S) (H : B ⋙ tensorRight S ⟶ T) (a b : S _⦋0⦌)
    (φ : (mapSpace T (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk ((mapSpace.precomp (insertParam B a ≫ H) (Local.model C)).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((mapSpace.precomp (insertParam B b ≫ H) (Local.model C)).app (op ⦋0⦌) φ) := by
  let pr : B ⋙ tensorRight S ⟶ B := { app := fun d ↦ fst (B.obj d) S }
  have hpr : Local.IsLocal pr := Local.isLocal_of_levelwise fun d ↦
    (Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_fst_of_contractible hS (B.obj d))
  have hbij := ((Bridge.isWeakEquivalence_iff _).1 (hpr.isWeakEquivalence hC)).bijective_mapπ₀
  obtain ⟨y, hy⟩ := hbij.2 (SSet.π₀.mk ((mapSpace.precomp H (Local.model C)).app (op ⦋0⦌) φ))
  have key : ∀ c : S _⦋0⦌,
      SSet.π₀.mk ((mapSpace.precomp (insertParam B c ≫ H) (Local.model C)).app (op ⦋0⦌) φ) = y := by
    intro c
    have e : insertParam B c ≫ pr = 𝟙 B := NatTrans.ext (funext fun d ↦ lift_fst _ _)
    rw [Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply, ← SSet.mapπ₀_mk, ← hy,
      ← SSet.mapπ₀_comp_apply, ← Canon.mapSpace.precomp_comp, e, Canon.mapSpace.precomp_id,
      SSet.mapπ₀_id_apply]
  rw [key a, key b]

namespace TwoDim

open RotationSphere

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The square of the cap and the standard disc have values in one component.** -/
theorem π₀_mk_capSquare_eq (hC : IsSymmetricMonoidalComplete C) (s : directionSimplices _⦋0⦌)
    (k : corep discIndex ⟶ (part pairCorner).toDiagram)
    (hk : k ≫ (part pairCorner).ι = faceMap cornerVertices (Function.Embedding.refl (Fin 1)))
    (φ : (mapSpace (fieldBord (frameType 2 2)) (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk ((mapSpace.precomp (k ≫ planeCap s) (Local.model C)).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((mapSpace.precomp discCell (Local.model C)).app (op ⦋0⦌) φ) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  obtain ⟨k', hk', hstart⟩ := exists_capPath s
  obtain rfl : k' = k := (cancel_mono (part pairCorner).ι).1 (hk'.trans hk.symm)
  rw [← hstart, π₀_mk_precomp_insertParam_eq hT
      ((Bridge.isWeakEquivalence_iff _).2 isWeakEquivalence_stdSimplex_one_from) _ _
      (SSet.stdSimplex.obj₀Equiv.symm 1) φ, ← insertParam_capEnd,
    π₀_mk_precomp_insertParam_eq hT isContractible_minimumSquares _ _ discExtremum φ,
    insertParam_discExtremum, discCell]

/-- **Relative to the boundaries, the square of the cap and the standard disc have the same
values**: over every theory of bordisms without critical points the classes of values on the two
squares with paths of boundaries correspond, compatibly with the values of theories. -/
theorem nonempty_cellTransport_capSquare (hC : IsSymmetricMonoidalComplete C)
    (s : directionSimplices _⦋0⦌) (k : corep discIndex ⟶ (part pairCorner).toDiagram)
    (hk : k ≫ (part pairCorner).ι = faceMap cornerVertices (Function.Embedding.refl (Fin 1)))
    {v : (part (boundary 1 unitIndex)).toDiagram ⟶
      (regularSub (fieldStructure (frameType 2 2))).toDiagram}
    (hv : v ≫ (regularSub (fieldStructure (frameType 2 2))).ι =
      (part (boundary 1 unitIndex)).ι ≫ k ≫ planeCap s)
    (r : (mapSpace (regularSub (fieldStructure (frameType 2 2))).toDiagram (Local.model C)) _⦋0⦌) :
    Nonempty (CellTransport r hv discBoundary_ι) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  obtain ⟨k', hk', hstart⟩ := exists_capPath s
  obtain rfl : k' = k := (cancel_mono (part pairCorner).ι).1 (hk'.trans hk.symm)
  have w₁ := member_boundary (capPath (Sites.directionPoint s))
    (capPathBoundary (Sites.directionPoint s)) (capPathBoundary_ι _)
    (SSet.stdSimplex.obj₀Equiv.symm 1)
  have w₂ := member_boundary minimumCell minimumBoundary minimumBoundary_ι
    (capEnd (Sites.directionPoint s))
  have w₃ := member_boundary minimumCell minimumBoundary minimumBoundary_ι discExtremum
  obtain ⟨e₀⟩ := nonempty_cellTransport_of_eq r hv
    (cornerSquareBoundary_ι (Sites.directionPoint s)) hstart.symm
  obtain ⟨e₁⟩ := nonempty_cellTransport_of_family r hT rfl
    ((Bridge.isWeakEquivalence_iff _).2 isWeakEquivalence_stdSimplex_one_from)
    (capPathBoundary_ι (Sites.directionPoint s)) _ _ (cornerSquareBoundary_ι _) w₁
  obtain ⟨e₂⟩ := nonempty_cellTransport_of_eq r w₁ w₂ (insertParam_capEnd _).symm
  obtain ⟨e₃⟩ := nonempty_cellTransport_of_family r hT rfl isContractible_minimumSquares
    minimumBoundary_ι _ _ w₂ w₃
  obtain ⟨e₄⟩ := nonempty_cellTransport_of_eq r w₃ discBoundary_ι insertParam_discExtremum
  exact ⟨(((e₀.trans r e₁).trans r e₂).trans r e₃).trans r e₄⟩

/-- The square of a point of the fibre read on the standard disc is the value on it of the
underlying theory. -/
theorem discFibreEvaluation_fst_fst
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌) :
    discFibreEvaluation C u ≫ hoPullback.fst _ _ ≫ hoPullback.fst _ _ =
      hoPullback.fst _ _ ≫ coherentNat.precomp discCell (Functor.uncurry.obj C) := by
  have h := lift_const_rimEvaluation (C := C) discRim standardDiscVertex rfl
  dsimp only [discFibreEvaluation, baseEvaluation]
  rw [fixedEndEvaluation_eq_map, hoPullback.map_fst_assoc]
  refine congrArg (hoPullback.fst _ _ ≫ ·) ?_
  refine (congrArg (· ≫ hoPullback.fst _ _) h).trans ?_
  rw [discValue, movedEnd, hoPullback.mk_fst]

/-- **The square of a point of the fibre read on the standard disc lies in the component of the
square of its cap.** -/
theorem π₀_mk_discFibreEvaluation_fst (hC : IsSymmetricMonoidalComplete C)
    (s : directionSimplices _⦋0⦌) (k : corep discIndex ⟶ (part pairCorner).toDiagram)
    (hk : k ≫ (part pairCorner).ι = faceMap cornerVertices (Function.Embedding.refl (Fin 1)))
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)
    (w : (fieldsFibre C u) _⦋0⦌) :
    SSet.π₀.mk ((Bridge.coherentNatIso (corep discIndex) (Functor.uncurry.obj C)).hom.app (op ⦋0⦌)
        ((discFibreEvaluation C u ≫ hoPullback.fst _ _ ≫ hoPullback.fst _ _).app (op ⦋0⦌) w)) =
      SSet.π₀.mk ((mapSpace.precomp (k ≫ planeCap s) (Local.model C)).app (op ⦋0⦌)
        ((Bridge.coherentNatIso (fieldBord (frameType 2 2)) (Functor.uncurry.obj C)).hom.app
          (op ⦋0⦌) ((hoPullback.fst _ _).app (op ⦋0⦌) w))) := by
  rw [π₀_mk_capSquare_eq hC s k hk, discFibreEvaluation_fst_fst]
  exact congrArg SSet.π₀.mk (congrArg (fun ψ ↦ ψ.app (op ⦋0⦌) ((hoPullback.fst _ _).app _ w))
    (Bridge.precomp_coherentNatIso discCell (Functor.uncurry.obj C)))

end TwoDim

end FusionFieldTheory
