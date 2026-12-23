import Canon.CobordismLow.DimensionTwo.Proofs.Small.Local
import Canon.CobordismProgram.Strata.Proofs.Excision.Existence

/-!
# Excision inside the families with a side condition

Let a subdiagram contain with a family all its pieces, be decided near each parameter, have
margins for windows and contain the small boxes of thin members with a side condition.  Then,
inside the families with the side condition, it is local in all of them: it includes locally in
the tower with admissible cuts, and deformations to thin members make the robust families of the
top of the tower all robust families with the side condition.

## Main results

* `CobordismProgram.Excision.isLocal_le_sideSub_of_deformation`: from a deformation.
* `CobordismProgram.Excision.isLocal_le_sideSub`: from thinness of thin members.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Excision

open CobordismLow

variable {n : ℕ} {D : FieldType n} {S : Side D} {Y : Local.Sub (Opens.fieldBord D)}
  (hY : Stage.IsHereditary Y 0) (hYloc : Tower.IsLocalInParameter Y)
  (hYmargin : Tower.HasWindowMargin Y)

variable (S Y) in
/-- The last member of the tower with admissible cuts, inside the side condition. -/
abbrev topSub : Local.Sub (Opens.fieldBord D) := Local.Sub.inter (sideTower S Y n) (sideSub S)

include hYloc in
/-- The top of the tower is decided near each parameter. -/
theorem isLocalInParameter_topSub : Tower.IsLocalInParameter (topSub S Y) := fun x h ↦
  ⟨isLocalInParameter_sideTower hYloc n x fun s ↦
      let ⟨O, hO, hs, hu⟩ := h s; ⟨O, hO, hs, fun u hu' ↦ (hu u hu').1⟩,
    isLocalInParameter_sideSub S x fun s ↦
      let ⟨O, hO, hs, hu⟩ := h s; ⟨O, hO, hs, fun u hu' ↦ (hu u hu').2⟩⟩

include hY hYloc hYmargin in
/-- **Excision from a deformation.** If every robust family with the side condition whose boundary
is robust for the top of the tower deforms into the robust families of that top relative to the
boundary, keeping the side condition, then the first member is local in all families with the side
condition. -/
theorem isLocal_le_sideSub_of_deformation
    (hdeform : ∀ {d : Local.Index n} {l : ℕ} (x : ((Opens.fieldBord D).obj d) _⦋l⦌),
      (Tower.robustUnion (sideSub S)).Mem x →
      (∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
        (Tower.robustUnion (topSub S Y)).Mem (((Opens.fieldBord D).obj d).map α.op x)) →
      ∃ Φ : ∀ {a : ℕ}, C(TopologicalSimplex a, I × TopologicalSimplex l) →
          ((Opens.fieldBord D).obj d) _⦋a⦌,
        (∀ {a a' : ℕ} (α : ⦋a⦌ ⟶ ⦋a'⦌) (w : C(TopologicalSimplex a',
            I × TopologicalSimplex l)),
          ((Opens.fieldBord D).obj d).map α.op (Φ w) =
            Φ (w.comp (TopologicalSimplex.map α))) ∧
        (∀ {a : ℕ} (u : C(TopologicalSimplex a, TopologicalSimplex l)),
          Φ ((ContinuousMap.const _ (0 : I)).prodMk u) = (Stage.fieldPullbacks D).pull u x) ∧
        (∀ {a : ℕ} (w : C(TopologicalSimplex a, I × TopologicalSimplex l)),
          (Tower.robustUnion (sideSub S)).Mem (Φ w)) ∧
        ∀ {a : ℕ} (w : C(TopologicalSimplex a, I × TopologicalSimplex l)),
          (∀ s, (w s).1 = 1 ∨ ∃ j, (w s).2.1 j = 0) → (Tower.robustUnion (topSub S Y)).Mem (Φ w)) :
    Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_right Y (sideSub S))) := by
  let Z := sideSub S
  let T := topSub S Y
  have hTloc : Tower.IsLocalInParameter T := isLocalInParameter_topSub hYloc
  have hTmargin : Tower.HasMargin T := hasMargin_sideTower hYmargin
  have hTpull : ∀ {d : Local.Index n} {l l' : ℕ}
      (u : C(TopologicalSimplex l', TopologicalSimplex l)) {x : ((Opens.fieldBord D).obj d) _⦋l⦌},
      T.Mem x → T.Mem ((Stage.fieldPullbacks D).pull u x) := fun {_ _ _} u {_} h ↦
    ⟨Tower.mem_pull_of_isHereditary (isHereditary_sideTower hY n le_rfl) u h.1,
      mem_pull_sideSub S u h.2⟩
  have hY₀ : Tower.IsTrimClosed (Local.Sub.inter Y Z) := fun r x h ↦
    ⟨Tower.isTrimClosed_of_isHereditary hY r h.1, isTrimClosed_sideSub S r h.2⟩
  have hY₀pull : ∀ {d : Local.Index n} {l l' : ℕ}
      (u : C(TopologicalSimplex l', TopologicalSimplex l)) {x : ((Opens.fieldBord D).obj d) _⦋l⦌},
      (Local.Sub.inter Y Z).Mem x →
        (Local.Sub.inter Y Z).Mem ((Stage.fieldPullbacks D).pull u x) := fun {_ _ _} u {_} h ↦
    ⟨Tower.mem_pull_of_isHereditary hY u h.1, mem_pull_sideSub S u h.2⟩
  have hle : Local.Sub.inter Y Z ≤ T := fun _ _ _ h ↦ ⟨le_sideTower hY n le_rfl _ h.1, h.2⟩
  have hYR : Local.IsLocal (Local.Sub.homOfLE (Tower.le_robustUnion hle hY₀ hY₀pull)) :=
    Tower.isLocal_le_robustUnion hle hY₀ hY₀pull hTpull
      (Tower.mem_trim_of_hasMargin hTpull hTloc hTmargin) (isLocal_le_sideTower hY n le_rfl hle)
  have hZid : Local.IsLocal (Local.Sub.homOfLE (le_refl Z)) := by
    have : IsIso (Local.Sub.homOfLE (le_refl Z)) :=
      inferInstanceAs (IsIso (CategoryStruct.id Z.toDiagram))
    exact Local.isLocal_of_isIso _
  have hZtrim : Tower.IsTrimClosed Z := isTrimClosed_sideSub S
  have hZR : Local.IsLocal (Local.Sub.homOfLE
      (Tower.le_robustUnion le_rfl hZtrim (mem_pull_sideSub S))) :=
    Tower.isLocal_le_robustUnion le_rfl hZtrim (mem_pull_sideSub S) (mem_pull_sideSub S)
      (fun r _ _ h ↦ hZtrim r h) hZid
  have hRR : Tower.robustUnion T ≤ Tower.robustUnion Z :=
    fun _ _ _ ⟨j, h⟩ ↦ ⟨j, fun u r hr ↦ (h u r hr).2⟩
  have hrobust : Local.IsLocal (Local.Sub.homOfLE hRR) := Local.isLocal_of_levelwise fun d ↦ by
    have : SSet.KanComplex ((Opens.fieldBord D).obj d) :=
      Canon.kanComplex_fieldStructure D (Bridge.toCanonGamma.obj d.1, d.2)
    have := Tower.kanComplex_robustUnion hTloc hTmargin d
    have := Tower.kanComplex_robustUnion (isLocalInParameter_sideSub S) (hasMargin_sideSub S) d
    refine (Stage.fieldPullbacks D).isWeakEquivalence_homOfLE_of_deformations hRR
      (fun {_ _ _} u {_} h ↦ (Tower.mem_robustUnion_iff (isLocalInParameter_sideSub S)
        (hasMargin_sideSub S)).2 fun s ↦ ?_)
      fun x hxZ hx ↦ hdeform x hxZ hx
    rw [(Stage.fieldPullbacks D).pull_pull]
    exact (Tower.mem_robustUnion_iff (isLocalInParameter_sideSub S) (hasMargin_sideSub S)).1 h
      (u s)
  refine hZR.of_comp_right ?_
  have h := hYR.comp hrobust
  rw [Local.Sub.homOfLE_comp] at h ⊢
  exact h

include hY hYloc hYmargin in
/-- **Excision.** A hereditary subdiagram with margins is local in the families with a side
condition when their thin members are thin for the side condition and have their small boxes in
the subdiagram. -/
theorem isLocal_le_sideSub
    (hthin : ∀ {d : Local.Index n} (y : ((Opens.fieldBord D).obj d) _⦋0⦌), (sideSub S).Mem y →
      ∀ (lo hi : Fin n → ℝ),
        (lo = fun j ↦ (Tower.trimGrid (Tower.halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0
            (stdSimplex.vertex 0)) →
        (hi = fun j ↦ (Tower.trimGrid (Tower.halfScale 0) (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _)
            (stdSimplex.vertex 0)) →
        Generic.IsThinOver (StructuredFamily.family
          (y : StructuredFamily (fieldStructure D) _ _ _)) (stdSimplex.vertex 0) lo hi →
        IsThinFor S (y : StructuredFamily (fieldStructure D) _ _ _) (stdSimplex.vertex 0) lo hi ∧
          ∃ δ > 0, ∀ L H : Fin n → ℝ, (∀ i, H i - L i ≤ δ) → lo ≤ L → H ≤ hi →
            Tower.ContainsPieces Y 0 (y : StructuredFamily (fieldStructure D) _ _ _) L H) :
    Local.IsLocal (Local.Sub.homOfLE (Local.Sub.inter_le_right Y (sideSub S))) :=
  isLocal_le_sideSub_of_deformation hY hYloc hYmargin fun x hxZ hx ↦
    Tower.exists_deformation_robustUnion (isLocalInParameter_topSub hYloc)
      (hasMargin_sideTower hYmargin) (isLocalInParameter_sideSub S) (hasMargin_sideSub S)
      (isTrimClosed_sideSub S)
      (fun y hy h ↦
        let ⟨hfor, hsmall⟩ := hthin y hy _ _ rfl rfl h
        isTrimmable_sideTower y hy rfl rfl hfor hsmall)
      x hxZ hx

end CobordismProgram.Excision
