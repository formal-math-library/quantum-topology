import Canon.CobordismLow.Structured.Proofs.Tower.RobustAll
import Canon.Lemmas.HigherCat.HoPullbackLift

/-!
# A class of bordisms is local in a larger one over small boxes

Let `Y` be a subdiagram of bordisms with fields which contains with a family all its pieces, is
decided near each parameter and has margins for windows, inside a larger subdiagram `Z` with the
same properties and containing all stages of the tower over `Y`.  If the small boxes of the members
of `Z` which are thin over their boxes trimmed by one half have all their pieces in `Y`, then `Y`
includes locally in `Z`: both include locally in their robust families, and by deformations to
generic position inside the robust families of `Z` those of the last stage over `Y` include by a
weak equivalence in these at every index.

## Main definitions

* `CobordismLow.Local.Pullbacks.restrict`: pullbacks of the simplices of a subdiagram.

## Main results

* `CobordismLow.Tower.isLocal_homOfLE_of_small`.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat

noncomputable section

namespace CobordismLow.Local

variable {N : ℕ} {X : Diagram N}

/-- The pullbacks of the simplices of a diagram restrict to a subdiagram which they keep. -/
def Pullbacks.restrict (P : Pullbacks X) (B : Sub X)
    (hB : ∀ {d : Index N} {a b : ℕ}
      (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b)) {σ : (X.obj d) _⦋b⦌},
        B.Mem σ → B.Mem (P.pull u σ)) : Pullbacks B.toDiagram where
  pull u σ := ⟨P.pull u σ.1, hB u σ.2⟩
  pull_map α σ := Subtype.ext (P.pull_map α σ.1)
  pull_pull v u σ := Subtype.ext (P.pull_pull v u σ.1)
  map_pull f _ _ u σ := Subtype.ext (P.map_pull f u σ.1)

/-- A subdiagram with Kan levels of one with Kan levels includes by a weak equivalence at every
index as soon as each simplex of the larger one with boundary in it deforms into it relative to
the boundary, inside the larger one. -/
theorem Pullbacks.isWeakEquivalence_homOfLE_of_deformations (P : Pullbacks X) {A B : Sub X}
    (hle : A ≤ B) (hB : ∀ {d : Index N} {a b : ℕ}
      (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b)) {σ : (X.obj d) _⦋b⦌},
        B.Mem σ → B.Mem (P.pull u σ))
    {d : Index N} [SSet.KanComplex (A.set d : SSet.{0})] [SSet.KanComplex (B.set d : SSet.{0})]
    (h : ∀ {l : ℕ} (x : (X.obj d) _⦋l⦌), B.Mem x →
      (∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
        A.Mem ((X.obj d).map α.op x)) →
      ∃ Φ : ∀ {a : ℕ}, C(Canon.TopologicalSimplex a,
          unitInterval × Canon.TopologicalSimplex l) → (X.obj d) _⦋a⦌,
        (∀ {a a' : ℕ} (α : ⦋a⦌ ⟶ ⦋a'⦌) (w : C(Canon.TopologicalSimplex a',
            unitInterval × Canon.TopologicalSimplex l)),
          (X.obj d).map α.op (Φ w) = Φ (w.comp (Canon.TopologicalSimplex.map α))) ∧
        (∀ {a : ℕ} (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex l)),
          Φ ((ContinuousMap.const _ (0 : unitInterval)).prodMk u) = P.pull u x) ∧
        (∀ {a : ℕ} (w : C(Canon.TopologicalSimplex a,
          unitInterval × Canon.TopologicalSimplex l)), B.Mem (Φ w)) ∧
        ∀ {a : ℕ} (w : C(Canon.TopologicalSimplex a,
            unitInterval × Canon.TopologicalSimplex l)),
          (∀ s, (w s).1 = 1 ∨ ∃ j, (w s).2.1 j = 0) → A.Mem (Φ w)) :
    HigherCat.IsWeakEquivalence ((Sub.homOfLE hle).app d) := by
  let A' : Sub B.toDiagram := Sub.preimage B.ι A
  let φ : A.toDiagram ⟶ A'.toDiagram := Sub.lift (Sub.homOfLE hle) A' fun z ↦ z.2
  have : IsIso φ := Sub.isIso_lift (Sub.homOfLE hle) A' (fun z ↦ z.2)
    (fun {_ _} _ _ e ↦ Subtype.ext (congrArg Subtype.val e :))
    fun z hz ↦ ⟨⟨z.1, hz⟩, Subtype.ext rfl⟩
  have : SSet.KanComplex (B.toDiagram.obj d) :=
    inferInstanceAs (SSet.KanComplex (B.set d : SSet.{0}))
  have : IsIso (φ.app d) := NatIso.isIso_app_of_isIso φ d
  have : SSet.KanComplex (A.toDiagram.obj d) :=
    inferInstanceAs (SSet.KanComplex (A.set d : SSet.{0}))
  have : SSet.KanComplex (A'.set d : SSet.{0}) :=
    kanComplex_of_isIso (X := A.toDiagram.obj d) (Y := A'.toDiagram.obj d) (inv (φ.app d))
  have hA' := (P.restrict B hB).isWeakEquivalence_ι_of_deformations A' (d := d) fun {l} x hx ↦ by
    obtain ⟨Φ, hmap, hzero, hBΦ, hend⟩ := h x.1 x.2 hx
    exact ⟨fun w ↦ ⟨Φ w, hBΦ w⟩, fun α w ↦ Subtype.ext (hmap α w),
      fun u ↦ Subtype.ext (hzero u), hend⟩
  rw [← Sub.lift_ι (Sub.homOfLE hle) A' fun z ↦ z.2, NatTrans.comp_app]
  exact (isWeakEquivalence_of_isIso (φ.app d)).comp hA'

end CobordismLow.Local

namespace CobordismLow.Tower

open Opens (fieldBord)
open Stage (stageTower)

variable {n : ℕ} {D : FieldType n} {Y Z : Local.Sub (fieldBord D)}

/-- **Locality over small boxes.** A hereditary class with window margins is local in a larger
one which contains the stages over it, when the pieces of the thin members of the larger one over
small boxes lie in it. -/
theorem isLocal_homOfLE_of_small (hY : Stage.IsHereditary Y 0) (hYloc : IsLocalInParameter Y)
    (hYmargin : HasWindowMargin Y) (hZ : Stage.IsHereditary Z 0) (hZloc : IsLocalInParameter Z)
    (hZmargin : HasMargin Z) (hstages : stageTower Y n ≤ Z) (hle : Y ≤ Z)
    (hsmall : ∀ {d : Local.Index n} (y : ((fieldBord D).obj d) _⦋0⦌), Z.Mem y →
      ∀ (lo hi : Fin n → ℝ),
        (lo = fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0
            (stdSimplex.vertex 0)) →
        (hi = fun j ↦ (trimGrid (halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _)
            (stdSimplex.vertex 0)) →
        Generic.IsThinOver (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)) (stdSimplex.vertex 0) lo hi →
        ∃ δ > 0, ∀ L H : Fin n → ℝ, (∀ i, H i - L i ≤ δ) → lo ≤ L → H ≤ hi →
          ContainsPieces Y 0 (y : StructuredFamily (fieldStructure D) _ _ _) L H) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  have hT := Stage.isHereditary_stageTower hY n le_rfl
  have hTloc : IsLocalInParameter (stageTower Y n) :=
    Stage.isLocalInParameter_stageTower_of D hYloc n
  have hTmargin : HasMargin (stageTower Y n) := hasMargin_stageTower_of_windowMargin hYmargin
  have hYT := Stage.le_stageTower hY n le_rfl
  have hYR : Local.IsLocal (Local.Sub.homOfLE
      (le_robustUnion hYT (isTrimClosed_of_isHereditary hY) (mem_pull_of_isHereditary hY))) :=
    isLocal_le_robustUnion hYT (isTrimClosed_of_isHereditary hY) (mem_pull_of_isHereditary hY)
      (mem_pull_of_isHereditary hT) (mem_trim_of_hasMargin (mem_pull_of_isHereditary hT) hTloc
        hTmargin) (Stage.isLocal_le_stageTower hY n le_rfl)
  have hZid : Local.IsLocal (Local.Sub.homOfLE (le_refl Z)) := by
    have : IsIso (Local.Sub.homOfLE (le_refl Z)) :=
      inferInstanceAs (IsIso (CategoryTheory.CategoryStruct.id Z.toDiagram))
    exact Local.isLocal_of_isIso _
  have hZR : Local.IsLocal (Local.Sub.homOfLE
      (le_robustUnion le_rfl (isTrimClosed_of_isHereditary hZ) (mem_pull_of_isHereditary hZ))) :=
    isLocal_le_robustUnion le_rfl (isTrimClosed_of_isHereditary hZ) (mem_pull_of_isHereditary hZ)
      (mem_pull_of_isHereditary hZ) (fun r _ _ h ↦ isTrimClosed_of_isHereditary hZ r h) hZid
  have hRR : robustUnion (stageTower Y n) ≤ robustUnion Z :=
    fun _ _ _ ⟨j, h⟩ ↦ ⟨j, fun u r hr ↦ hstages _ (h u r hr)⟩
  have hrobust : Local.IsLocal (Local.Sub.homOfLE hRR) := Local.isLocal_of_levelwise fun d ↦ by
    have : SSet.KanComplex ((fieldBord D).obj d) :=
      Canon.kanComplex_fieldStructure D (Bridge.toCanonGamma.obj d.1, d.2)
    have := kanComplex_robustUnion hTloc hTmargin d
    have := kanComplex_robustUnion hZloc hZmargin d
    refine (Stage.fieldPullbacks D).isWeakEquivalence_homOfLE_of_deformations hRR
      (fun {_ _ _} u {_} h ↦ (mem_robustUnion_iff hZloc hZmargin).2 fun s ↦ ?_)
      fun x hxZ hx ↦ exists_deformation_robustUnion hTloc hTmargin hZloc hZmargin
        (isTrimClosed_of_isHereditary hZ)
        (fun y hy hthin ↦ exists_trim_mem_stageTower_of_small y (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
          hthin (hsmall y hy _ _ rfl rfl hthin)) x hxZ hx
    rw [(Stage.fieldPullbacks D).pull_pull]
    exact (mem_robustUnion_iff hZloc hZmargin).1 h (u s)
  refine hZR.of_comp_right ?_
  have := hYR.comp hrobust
  rwa [Local.Sub.homOfLE_comp] at this ⊢

end CobordismLow.Tower
