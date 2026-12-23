import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.UpperHalf

/-!
# A cap moved along a path of its boundary

When the path of the boundary of a cell extends to the boundary of the cap, a pair of a map and a
cell moves to the cell of a chosen cap exactly when any one cap on the start of that path with this
cell is chosen: such a cap moves along the path, and its components do not change.

## Main results

* `CobordismGeneral.Values.mk_mem_homotopyClasses_cellPairClasses_iff`
* `CobordismGeneral.Values.mk_mem_upperClasses_iff_cap`: **the same on the upper half.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra CobordismLow
open SSet.modelCategoryQuillen
open Canon (mapSpace)
open CobordismGeneral.Slices (forgetLast)

noncomputable section

namespace CobordismGeneral.Values

section Moved

variable {n : ℕ} {Z : Local.Diagram n} {O B E Q N : Local.Diagram n} {w : E ⟶ O} {i' : E ⟶ Q}
  {i : O ⟶ B} {c : Q ⟶ B}

/-- Pairs over the path `Hw` of the boundary of the cell are chosen exactly when any one cap with
their cell over the start of an extension `Hv` of the path to the boundary of the cap is. -/
theorem mk_mem_homotopyClasses_cellPairClasses_iff (hZ : Canon.IsInjectivelyFibrant Z)
    [Mono i] [Mono i'] (sq : IsPushout w i' i c) {v₀ v₁ : O ⟶ N} {w₀ : E ⟶ N}
    {Hw : E ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ N} {Hv : O ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ N}
    (hv₀ : ∀ d, SSet.ι₀ ≫ Hv.app d = v₀.app d) (hv₁ : ∀ d, SSet.ι₁ ≫ Hv.app d = v₁.app d)
    (hHw : Functor.whiskerRight w _ ≫ Hv = Hw) (hw₀ : ∀ d, SSet.ι₀ ≫ Hw.app d = w₀.app d)
    (U : Set (SSet.π₀ (mapSpace B Z)))
    (y : (pullback (mapSpace.precomp w₀ Z) (mapSpace.precomp i' Z) : SSet.{0}) _⦋0⦌)
    (b : (mapSpace B Z) _⦋0⦌)
    (hi : (mapSpace.precomp i Z).app (op ⦋0⦌) b =
      (mapSpace.precomp v₀ Z).app (op ⦋0⦌)
        ((pullback.fst (mapSpace.precomp w₀ Z) (mapSpace.precomp i' Z)).app (op ⦋0⦌) y))
    (hc : (mapSpace.precomp c Z).app (op ⦋0⦌) b =
      (pullback.snd (mapSpace.precomp w₀ Z) (mapSpace.precomp i' Z)).app (op ⦋0⦌) y) :
    SSet.π₀.mk y ∈ homotopyClasses (Canon.mapSpace.precompHomotopy Hw Z) _
        (cellPairClasses sq v₁ U) ↔ SSet.π₀.mk b ∈ U := by
  have (X : Local.Diagram n) : SSet.KanComplex (mapSpace X Z) := Canon.mapSpace.kanComplex hZ
  have : Fibration (mapSpace.precomp i Z) := Canon.mapSpace.fibration_precomp i hZ
  have : Fibration (mapSpace.precomp i' Z) := Canon.mapSpace.fibration_precomp i' hZ
  set a := (pullback.fst (mapSpace.precomp w₀ Z) (mapSpace.precomp i' Z)).app (op ⦋0⦌) y
  let q : (Δ[0] : SSet.{0}) ⟶ pullback (mapSpace.precomp v₀ Z) (mapSpace.precomp i Z) :=
    pullback.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b)
      (SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, hi]))
  have hq₁ : (pullback.fst (mapSpace.precomp v₀ Z) (mapSpace.precomp i Z)).app (op ⦋0⦌)
      (SSet.yonedaEquiv q) = a := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hq₂ : (pullback.snd (mapSpace.precomp v₀ Z) (mapSpace.precomp i Z)).app (op ⦋0⦌)
      (SSet.yonedaEquiv q) = b := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  obtain ⟨z, eb, hz, heb⟩ := exists_lift_track (p := mapSpace.precomp i Z)
    (Canon.mapSpace.ι₀_precompHomotopy hv₀ Z) (Canon.mapSpace.ι₁_precompHomotopy hv₁ Z)
    (SSet.yonedaEquiv q)
  rw [hq₁] at hz heb
  let b₁ := (pullback.snd (mapSpace.precomp v₁ Z) (mapSpace.precomp i Z)).app (op ⦋0⦌) z
  have hfst : (pullback.fst (mapSpace.precomp (w ≫ v₁) Z) (mapSpace.precomp i' Z)).app (op ⦋0⦌)
      ((cellPairs sq v₁ Z).app (op ⦋0⦌) z) = a := by
    rw [← NatTrans.comp_app_apply, cellPairs_fst, hz]
  have hsnd : (pullback.snd (mapSpace.precomp (w ≫ v₁) Z) (mapSpace.precomp i' Z)).app (op ⦋0⦌)
      ((cellPairs sq v₁ Z).app (op ⦋0⦌) z) = (mapSpace.precomp c Z).app (op ⦋0⦌) b₁ := by
    rw [← NatTrans.comp_app_apply, cellPairs_snd]
    rfl
  let ed : SSet.Edge ((pullback.snd (mapSpace.precomp w₀ Z) (mapSpace.precomp i' Z)).app _ y)
      ((pullback.snd (mapSpace.precomp (w ≫ v₁) Z) (mapSpace.precomp i' Z)).app _
        ((cellPairs sq v₁ Z).app (op ⦋0⦌) z)) :=
    SSet.Edge.mk ((mapSpace.precomp c Z).app (op ⦋1⦌) eb.edge)
      (by rw [← SSet.δ_naturality_apply, eb.src_eq, hq₂, hc])
      (by rw [← SSet.δ_naturality_apply, eb.tgt_eq, hsnd])
  have hnat := precompHomotopy_natural (f := w) (g := 𝟙 N) (H₀ := Hw) (H := Hv)
    ((Category.comp_id _).trans hHw.symm) Z
  rw [Canon.mapSpace.precomp_id, MonoidalCategory.id_whiskerRight, Category.id_comp] at hnat
  have hed : (mapSpace.precomp i' Z).app _ ed.edge =
      (Canon.mapSpace.precompHomotopy Hw Z).app _ (track a) := by
    change (mapSpace.precomp i' Z).app _ ((mapSpace.precomp c Z).app (op ⦋1⦌) eb.edge) = _
    rw [← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp, ← sq.w,
      Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply, heb, ← NatTrans.comp_app_apply, hnat]
  have hw₁ : ∀ d, SSet.ι₁ ≫ Hw.app d = (w ≫ v₁).app d := fun d ↦ by
    rw [← hHw, NatTrans.comp_app, NatTrans.comp_app, ← hv₁, ← Category.assoc]
    exact congrArg (· ≫ Hv.app d) (SSet.ι₁_comp (w.app d))
  rw [mk_mem_homotopyClasses_iff (Canon.mapSpace.ι₀_precompHomotopy hw₀ Z)
      (Canon.mapSpace.ι₁_precompHomotopy hw₁ Z) _ ed hfst.symm hed,
    mk_mem_cellPairClasses_iff sq v₁ U _ b₁ (by
      rw [hfst, hz, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.condition])
      hsnd.symm]
  exact iff_of_eq (congrArg (· ∈ U) (SSet.π₀.sound
    (SSet.Edge.mk eb.edge (eb.src_eq.trans hq₂) eb.tgt_eq)).symm)

end Moved

variable {n : ℕ} {C : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} (n + 2)}
  {O B E R : Local.Diagram (n + 1)} {vT : forgetLast (n + 1) ⋙ O ⟶ overlapDiagram n} {i : O ⟶ B}
  {e : E ⟶ O} {ιE : E ⟶ R} {k : R ⟶ B}

/-- **A pair of the upper half is chosen exactly when a cap over the start of the path is.** -/
theorem mk_mem_upperClasses_iff_cap (hC : HigherCat.IsSymmetricMonoidalComplete C)
    (sq : IsPushout e ιE i k) [Mono i] [Mono ιE]
    {Hw : (forgetLast (n + 1) ⋙ E) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ overlapDiagram n}
    {w : forgetLast (n + 1) ⋙ E ⟶ overlapDiagram n}
    {Hv : (forgetLast (n + 1) ⋙ O) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ overlapDiagram n}
    {v₀ : forgetLast (n + 1) ⋙ O ⟶ overlapDiagram n}
    (hv₀ : ∀ d, SSet.ι₀ ≫ Hv.app d = v₀.app d)
    (hv₁ : ∀ d, SSet.ι₁ ≫ Hv.app d = vT.app d)
    (hHw : Functor.whiskerRight (Functor.whiskerLeft (forgetLast (n + 1)) e) _ ≫ Hv = Hw)
    (hw₀ : ∀ d, SSet.ι₀ ≫ Hw.app d = w.app d)
    (U : Set (SSet.π₀ (mapSpace B (Local.model
      (C ⋙ HigherCat.NUpleSimplicialSpace.truncation (n + 1) 1)))))
    (y : (pullback (mapSpace.precomp w (Local.model C))
      (sideRestriction C ιE) : SSet.{0}) _⦋0⦌)
    (b : (mapSpace (forgetLast (n + 1) ⋙ B) (Local.model C)) _⦋0⦌)
    (hi : (sideRestriction C i).app (op ⦋0⦌) b = (mapSpace.precomp v₀ (Local.model C)).app (op ⦋0⦌)
      ((pullback.fst (mapSpace.precomp w (Local.model C)) (sideRestriction C ιE)).app (op ⦋0⦌) y))
    (hc : (sideRestriction C k).app (op ⦋0⦌) b =
      (pullback.snd (mapSpace.precomp w (Local.model C)) (sideRestriction C ιE)).app (op ⦋0⦌) y) :
    SSet.π₀.mk y ∈ upperClasses sq vT Hw w U ↔
      SSet.π₀.mk ((Slices.truncationReading C B).app (op ⦋0⦌) b) ∈ U := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have : Mono (Functor.whiskerLeft (forgetLast (n + 1)) ιE) :=
    Canon.mono_whiskerLeft (F := forgetLast (n + 1)) ιE inferInstance
  have : Mono (Functor.whiskerLeft (forgetLast (n + 1)) i) :=
    Canon.mono_whiskerLeft (F := forgetLast (n + 1)) i inferInstance
  rw [← SSet.mapπ₀_mk]
  exact mk_mem_homotopyClasses_cellPairClasses_iff (Local.isInjectivelyFibrant_model hT)
    (isPushout_forgetLast sq) hv₀ hv₁ hHw hw₀
    (SSet.mapπ₀ (Slices.truncationReading C B) ⁻¹' U) y b hi hc

end CobordismGeneral.Values
