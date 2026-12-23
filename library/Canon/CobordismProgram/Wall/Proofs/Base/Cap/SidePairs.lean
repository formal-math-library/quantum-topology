import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.MovedCap
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.UpperCap

/-!
# A half as pairs of the overlap and a moved cell

Let a half of the theories in one dimension more be seen, along comparisons of the half and of the
overlap, as theories one dimension down read backwards in their last direction, and let these be
pairs with a cap.  A path in the half from a given side to the cell of the cap, over a path in the
overlap, makes the theories of the half pairs of a theory on the overlap and that side, in the
components carried along the path.  The halves of the bordisms with regular walls are of this
kind, the comparisons being the tilts of the bordisms with walls of one dimension less.

## Main definitions

* `CobordismProgram.Walls.carriedClasses`: the components of pairs carried to a chosen cap.

## Main results

* `CobordismProgram.Walls.exists_isWeakEquivalence_carriedPairs`
* `CobordismProgram.Walls.mk_mem_carriedClasses_iff`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
  CobordismLow
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsLift)
open CobordismGeneral.Slices (forgetLast)
open CobordismGeneral.Values

noncomputable section

namespace CobordismProgram.Walls

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)}
  {O B E R : Local.Diagram (n + 1)} {i : O ⟶ B} {e : E ⟶ O} {ιE : E ⟶ R} {k : R ⟶ B}
  {Op : Local.Diagram (n + 2)}

/-- **The carried components**: pairs of a theory on the overlap and a side which moves, over the
path of its boundary, to the cell of a chosen cap read in one direction more. -/
def carriedClasses (sq : IsPushout e ιE i k) (vT : forgetLast (n + 1) ⋙ O ⟶ Op)
    (Hw : (forgetLast (n + 1) ⋙ E) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Op)
    (w : forgetLast (n + 1) ⋙ E ⟶ Op)
    (U : Set (SSet.π₀ (mapSpace B
      (Local.model (C ⋙ NUpleSimplicialSpace.truncation (n + 1) 1))))) :
    Set (SSet.π₀ (pullback (mapSpace.precomp w (Local.model C))
      (sideRestriction C ιE) : SSet.{0})) :=
  homotopyClasses (Canon.mapSpace.precompHomotopy Hw (Local.model C)) _
    (cellPairClasses (isPushout_forgetLast sq) vT
      (SSet.mapπ₀ (CobordismGeneral.Slices.truncationReading C B) ⁻¹' U))

variable (hC : IsSymmetricMonoidalComplete C) (sq : IsPushout e ιE i k) [Mono ιE]
  {Hw : (forgetLast (n + 1) ⋙ E) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Op}
  {w : forgetLast (n + 1) ⋙ E ⟶ Op} {vT : forgetLast (n + 1) ⋙ O ⟶ Op}
  (U : Set (SSet.π₀ (mapSpace B (Local.model (C ⋙ NUpleSimplicialSpace.truncation (n + 1) 1)))))

include hC in
/-- **A half is pairs of a theory on the overlap and a side.**  When theories one dimension down
are pairs with a cap in `U`, carried to the half by `φT` and to the overlap by `φN`, and a path in
the half leads from the side `r` to the cell of the carried cap, restriction is a weak equivalence
onto the carried components. -/
theorem exists_isWeakEquivalence_carriedPairs [Mono i] {N₁ T₁ : Local.Diagram (n + 1)}
    {a₁ : N₁ ⟶ T₁} {v₁ : O ⟶ N₁} {c₁ : B ⟶ T₁} {hc₁ : v₁ ≫ a₁ = i ≫ c₁}
    (hP : IsPairsForm (Z := Local.model (C ⋙ NUpleSimplicialSpace.truncation (n + 1) 1)) hc₁ U)
    {Rp : Local.Diagram (n + 2)} {jR : Op ⟶ Rp} {φT : forgetLast (n + 1) ⋙ T₁ ⟶ Rp}
    {φN : forgetLast (n + 1) ⋙ N₁ ⟶ Op}
    (hφ : Functor.whiskerLeft (forgetLast (n + 1)) a₁ ≫ φT = φN ≫ jR)
    (hφT : Canon.IsWeakEquivalence (mapSpace.precomp φT (Local.model C)))
    (hφN : Canon.IsWeakEquivalence (mapSpace.precomp φN (Local.model C)))
    (hv : vT = Functor.whiskerLeft (forgetLast (n + 1)) v₁ ≫ φN)
    (hw₀ : ∀ d, SSet.ι₀ ≫ Hw.app d = w.app d)
    (hw₁ : ∀ d, SSet.ι₁ ≫ Hw.app d =
      (Functor.whiskerLeft (forgetLast (n + 1)) e ≫ vT).app d)
    {Hr : (forgetLast (n + 1) ⋙ R) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Rp}
    (hH : Hw ≫ jR = Functor.whiskerRight (Functor.whiskerLeft (forgetLast (n + 1)) ιE) _ ≫ Hr)
    {r : forgetLast (n + 1) ⋙ R ⟶ Rp} (hr₀ : ∀ d, SSet.ι₀ ≫ Hr.app d = r.app d)
    (hr₁ : ∀ d, SSet.ι₁ ≫ Hr.app d = (Functor.whiskerLeft (forgetLast (n + 1)) k ≫
      Functor.whiskerLeft (forgetLast (n + 1)) c₁ ≫ φT).app d)
    (hr : w ≫ jR = Functor.whiskerLeft (forgetLast (n + 1)) ιE ≫ r) :
    ∃ h, Canon.IsWeakEquivalence
      (componentsLift (carriedClasses sq vT Hw w U) (pairsMap hr (Local.model C)) h) := by
  subst hv
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hF := Local.isInjectivelyFibrant_model hT
  have hK : ∀ W : Local.Diagram (n + 2), SSet.KanComplex (mapSpace W (Local.model C)) := fun W ↦
    Local.kanComplex_mapSpace_model hT W
  let F := forgetLast (n + 1)
  have : Mono (Functor.whiskerLeft F ιE) := Canon.mono_whiskerLeft (F := F) ιE inferInstance
  have : Mono (Functor.whiskerLeft F i) := Canon.mono_whiskerLeft (F := F) i inferInstance
  have := Canon.mapSpace.fibration_precomp (Functor.whiskerLeft F ιE) hF
  have hv : (Functor.whiskerLeft F v₁ ≫ φN) ≫ jR =
      Functor.whiskerLeft F i ≫ Functor.whiskerLeft F c₁ ≫ φT := by
    rw [Category.assoc, ← hφ, ← Category.assoc, ← Functor.whiskerLeft_comp, hc₁,
      Functor.whiskerLeft_comp, Category.assoc]
  have hcell : (Functor.whiskerLeft F e ≫ Functor.whiskerLeft F v₁ ≫ φN) ≫ jR =
      Functor.whiskerLeft F ιE ≫ Functor.whiskerLeft F k ≫ Functor.whiskerLeft F c₁ ≫ φT := by
    rw [Category.assoc, hv, ← Category.assoc, (isPushout_forgetLast sq).w, Category.assoc]
  have hhalf : IsPairsForm (Z := Local.model C) hv
      (SSet.mapπ₀ (CobordismGeneral.Slices.truncationReading C B) ⁻¹' U) :=
    (hP.of_truncation hC).of_comparison hF hφN hφT hφ hv
  exact exists_isWeakEquivalence_homotopyClasses (Canon.mapSpace.ι₀_precompHomotopy hw₀ _)
    (Canon.mapSpace.ι₁_precompHomotopy hw₁ _) (Canon.mapSpace.precompHomotopy Hr _)
    (precompHomotopy_natural hH _) (Canon.mapSpace.ι₀_precompHomotopy hr₀ _)
    (Canon.mapSpace.ι₁_precompHomotopy hr₁ _) _ _ _
    (hhalf.cell hF (isPushout_forgetLast sq) hcell)

include hC in
/-- **A pair is in the carried components exactly when a cap over the start of the path is
chosen.** -/
theorem mk_mem_carriedClasses_iff [Mono i]
    {Hv : (forgetLast (n + 1) ⋙ O) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Op}
    {v₀ : forgetLast (n + 1) ⋙ O ⟶ Op} (hv₀ : ∀ d, SSet.ι₀ ≫ Hv.app d = v₀.app d)
    (hv₁ : ∀ d, SSet.ι₁ ≫ Hv.app d = vT.app d)
    (hHw : Functor.whiskerRight (Functor.whiskerLeft (forgetLast (n + 1)) e) _ ≫ Hv = Hw)
    (hw₀ : ∀ d, SSet.ι₀ ≫ Hw.app d = w.app d)
    (y : (pullback (mapSpace.precomp w (Local.model C))
      (sideRestriction C ιE) : SSet.{0}) _⦋0⦌)
    (b : (mapSpace (forgetLast (n + 1) ⋙ B) (Local.model C)) _⦋0⦌)
    (hi : (sideRestriction C i).app (op ⦋0⦌) b =
      (mapSpace.precomp v₀ (Local.model C)).app (op ⦋0⦌) ((pullback.fst
        (mapSpace.precomp w (Local.model C)) (sideRestriction C ιE)).app (op ⦋0⦌) y))
    (hk : (sideRestriction C k).app (op ⦋0⦌) b = (pullback.snd
      (mapSpace.precomp w (Local.model C)) (sideRestriction C ιE)).app (op ⦋0⦌) y) :
    SSet.π₀.mk y ∈ carriedClasses sq vT Hw w U ↔
      SSet.π₀.mk ((CobordismGeneral.Slices.truncationReading C B).app (op ⦋0⦌) b) ∈ U := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have : Mono (Functor.whiskerLeft (forgetLast (n + 1)) ιE) :=
    Canon.mono_whiskerLeft (F := forgetLast (n + 1)) ιE inferInstance
  have : Mono (Functor.whiskerLeft (forgetLast (n + 1)) i) :=
    Canon.mono_whiskerLeft (F := forgetLast (n + 1)) i inferInstance
  rw [← SSet.mapπ₀_mk]
  exact mk_mem_homotopyClasses_cellPairClasses_iff (Local.isInjectivelyFibrant_model hT)
    (isPushout_forgetLast sq) hv₀ hv₁ hHw hw₀
    (SSet.mapπ₀ (CobordismGeneral.Slices.truncationReading C B) ⁻¹' U) y b hi hk

end CobordismProgram.Walls
