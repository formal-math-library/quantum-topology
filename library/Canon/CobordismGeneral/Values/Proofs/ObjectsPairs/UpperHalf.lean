import Canon.CobordismGeneral.Values.Proofs.CapHalves.HomotopyClasses
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.Halves
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.SliceInputs
import Canon.CobordismGeneral.Values.Proofs.Pairs.SquarePairs
import Canon.CobordismGeneral.Values.Proofs.Pairs.Truncation
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Homotopy

/-!
# The upper half as pairs of the overlap and a right side

When theories on the upper half are those of framed bordisms of one dimension less read in one
direction more, compatibly with the overlap, they are pairs of a theory on the overlap and a cap
of one dimension less.  A path from a right side to the carried cell of that cap, with boundary in
the overlap, turns them into pairs of a theory on the overlap and the right side.

## Main definitions

* `CobordismGeneral.Values.upperClasses`: the pairs whose right side moves, over the path of its
  boundary, to the cell of a chosen cap.

## Main results

* `CobordismGeneral.Values.exists_isWeakEquivalence_upperPairs`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord Canon.Bordism
  HomotopicalAlgebra CobordismLow
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsLift)
open CobordismGeneral.Slices (forgetLast)

noncomputable section

namespace CobordismGeneral.Values

section Naturality

variable {J : Type} [SmallCategory J] {X X₀ X' X₀' : J ⥤ SSet.{0}}

/-- The homotopy of restrictions is natural in the homotopy. -/
theorem precompHomotopy_natural {f : X₀ ⟶ X} {g : X₀' ⟶ X'}
    {H₀ : X₀ ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ X₀'} {H : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ X'}
    (h : H₀ ≫ g = Functor.whiskerRight f _ ≫ H) (Y : J ⥤ SSet.{0}) :
    Canon.mapSpace.precompHomotopy H Y ≫ mapSpace.precomp f Y =
      mapSpace.precomp g Y ▷ _ ≫ Canon.mapSpace.precompHomotopy H₀ Y := by
  ext l ⟨φ, t⟩
  refine NatTrans.ext (funext fun j ↦ ?_)
  refine SSet.hom_ext fun m ↦ ?_
  ext ⟨x, u⟩
  exact congrArg (fun y ↦ (φ.app j).app m (y, u)) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app h j) m)
    ((x, (SSet.yonedaEquiv.symm t).app m u) : (X₀.obj j).obj m × _)).symm

end Naturality

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)}
  {O B E R : Local.Diagram (n + 1)} {v : O ⟶ (regularFrames n).toDiagram} {i : O ⟶ B}
  {c : B ⟶ Opens.fieldBord (frameType (n + 1) (n + 1))} {e : E ⟶ O} {ιE : E ⟶ R} {k : R ⟶ B}

/-- A pushout stays one in one direction more. -/
theorem isPushout_forgetLast (sq : IsPushout e ιE i k) :
    IsPushout (Functor.whiskerLeft (forgetLast (n + 1)) e)
      (Functor.whiskerLeft (forgetLast (n + 1)) ιE) (Functor.whiskerLeft (forgetLast (n + 1)) i)
      (Functor.whiskerLeft (forgetLast (n + 1)) k) :=
  sq.map ((Functor.whiskeringLeft _ _ SSet.{0}).obj (forgetLast (n + 1)))

variable (C) in
/-- Restriction of a right side to its boundary, read in one direction more. -/
abbrev sideRestriction {E R : Local.Diagram (n + 1)} (ιE : E ⟶ R) :
    mapSpace (forgetLast (n + 1) ⋙ R) (Local.model C) ⟶
      mapSpace (forgetLast (n + 1) ⋙ E) (Local.model C) :=
  mapSpace.precomp (Functor.whiskerLeft (forgetLast (n + 1)) ιE) (Local.model C)

/-- **The components of the upper half**: pairs of a theory on the overlap and a right side which
moves, over the path `Hw` of its boundary, to the cell of a cap in `U`. -/
def upperClasses (sq : IsPushout e ιE i k) (vT : forgetLast (n + 1) ⋙ O ⟶ overlapDiagram n)
    (Hw : (forgetLast (n + 1) ⋙ E) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ overlapDiagram n)
    (w : forgetLast (n + 1) ⋙ E ⟶ overlapDiagram n)
    (U : Set (SSet.π₀ (mapSpace B
      (Local.model (C ⋙ NUpleSimplicialSpace.truncation (n + 1) 1))))) :
    Set (SSet.π₀ (pullback (mapSpace.precomp w (Local.model C))
      (sideRestriction C ιE) : SSet.{0})) :=
  homotopyClasses (Canon.mapSpace.precompHomotopy Hw (Local.model C)) _
    (cellPairClasses (isPushout_forgetLast sq) vT
      (SSet.mapπ₀ (Slices.truncationReading C B) ⁻¹' U))

variable (hC : IsSymmetricMonoidalComplete C) (sq : IsPushout e ιE i k) [Mono ιE]
  (Hw : (forgetLast (n + 1) ⋙ E) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ overlapDiagram n)
  {w : forgetLast (n + 1) ⋙ E ⟶ overlapDiagram n} {vT : forgetLast (n + 1) ⋙ O ⟶ overlapDiagram n}
  (hw₀ : ∀ j, SSet.ι₀ ≫ Hw.app j = w.app j)
  (hw₁ : ∀ j, SSet.ι₁ ≫ Hw.app j =
    (Functor.whiskerLeft (forgetLast (n + 1)) e ≫ vT).app j)
  (U : Set (SSet.π₀ (mapSpace B (Local.model (C ⋙ NUpleSimplicialSpace.truncation (n + 1) 1)))))

include hC hw₀ hw₁ in
/-- **Theories on the upper half are pairs of a theory on the overlap and a right side.**  Let
theories of framed bordisms in one dimension less be, in the truncation, pairs with a cap in `U`
whose boundary `v` and cell `R` form a pushout, let `φT` and `φN` carry them, read in one direction
more, to the upper half and the overlap by weak equivalences on theories, and let `Hr` be a path
with boundary `Hw` in the overlap from the right side to the carried cell.  Then restriction is a
weak equivalence onto the components `upperClasses`. -/
theorem exists_isWeakEquivalence_upperPairs [Mono i] {hc : v ≫ (regularFrames n).ι = i ≫ c}
    (hP : IsPairsForm (Z := Local.model (C ⋙ NUpleSimplicialSpace.truncation (n + 1) 1)) hc U)
    {φT : forgetLast (n + 1) ⋙ Opens.fieldBord (frameType (n + 1) (n + 1)) ⟶ halfDiagram n 1}
    {φN : forgetLast (n + 1) ⋙ (regularFrames n).toDiagram ⟶ overlapDiagram n}
    (hφ : Functor.whiskerLeft (forgetLast (n + 1)) (regularFrames n).ι ≫ φT =
      φN ≫ Functor.whiskerLeft (forgetLast (n + 1))
        (Local.Sub.homOfLE (overlapSub_le (n := n) (ε := 1))))
    (hT : Canon.IsWeakEquivalence (mapSpace.precomp φT (Local.model C)))
    (hN : Canon.IsWeakEquivalence (mapSpace.precomp φN (Local.model C)))
    (hv : vT = Functor.whiskerLeft (forgetLast (n + 1)) v ≫ φN)
    (Hr : (forgetLast (n + 1) ⋙ R) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ halfDiagram n 1)
    (hH : Hw ≫ Functor.whiskerLeft (forgetLast (n + 1))
        (Local.Sub.homOfLE (overlapSub_le (n := n) (ε := 1))) =
      Functor.whiskerRight (Functor.whiskerLeft (forgetLast (n + 1)) ιE) _ ≫ Hr)
    {r : forgetLast (n + 1) ⋙ R ⟶ halfDiagram n 1} (hr₀ : ∀ j, SSet.ι₀ ≫ Hr.app j = r.app j)
    (hr₁ : ∀ j, SSet.ι₁ ≫ Hr.app j = (Functor.whiskerLeft (forgetLast (n + 1)) k ≫
      Functor.whiskerLeft (forgetLast (n + 1)) c ≫ φT).app j)
    (hr : w ≫ Functor.whiskerLeft (forgetLast (n + 1))
        (Local.Sub.homOfLE (overlapSub_le (n := n) (ε := 1))) =
      Functor.whiskerLeft (forgetLast (n + 1)) ιE ≫ r) :
    ∃ h, Canon.IsWeakEquivalence
      (componentsLift (upperClasses sq vT Hw w U) (pairsMap hr (Local.model C)) h) := by
  subst hv
  have hZ := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hF := Local.isInjectivelyFibrant_model hZ
  have hK : ∀ W : Local.Diagram (n + 2), SSet.KanComplex (mapSpace W (Local.model C)) := fun W ↦
    Local.kanComplex_mapSpace_model hZ W
  let F := forgetLast (n + 1)
  have : Mono (Functor.whiskerLeft F ιE) := Canon.mono_whiskerLeft (F := F) ιE inferInstance
  have : Mono (Functor.whiskerLeft F i) := Canon.mono_whiskerLeft (F := F) i inferInstance
  have := Canon.mapSpace.fibration_precomp (Functor.whiskerLeft F ιE) hF
  let j := Functor.whiskerLeft F (Local.Sub.homOfLE (overlapSub_le (n := n) (ε := 1)))
  have hv : (Functor.whiskerLeft F v ≫ φN) ≫ j =
      Functor.whiskerLeft F i ≫ Functor.whiskerLeft F c ≫ φT := by
    rw [Category.assoc, ← hφ, ← Category.assoc, ← Functor.whiskerLeft_comp, hc,
      Functor.whiskerLeft_comp, Category.assoc]
  have hhalf : IsPairsForm (Z := Local.model C) hv
      (SSet.mapπ₀ (Slices.truncationReading C B) ⁻¹' U) :=
    (hP.of_truncation hC).of_comparison hF hN hT hφ hv
  have hcell : (Functor.whiskerLeft F e ≫ Functor.whiskerLeft F v ≫ φN) ≫ j =
      Functor.whiskerLeft F ιE ≫ Functor.whiskerLeft F k ≫ Functor.whiskerLeft F c ≫ φT := by
    rw [Category.assoc, hv, ← Category.assoc, (isPushout_forgetLast sq).w, Category.assoc]
  exact exists_isWeakEquivalence_homotopyClasses (Canon.mapSpace.ι₀_precompHomotopy hw₀ _)
    (Canon.mapSpace.ι₁_precompHomotopy hw₁ _) (Canon.mapSpace.precompHomotopy Hr _)
    (precompHomotopy_natural hH _) (Canon.mapSpace.ι₀_precompHomotopy hr₀ _)
    (Canon.mapSpace.ι₁_precompHomotopy hr₁ _) _ _ _
    (hhalf.cell hF (isPushout_forgetLast sq) hcell)

end CobordismGeneral.Values
