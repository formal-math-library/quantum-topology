import Canon.CobordismLow.DimensionOne.Proofs.Cells.StageSteps
import Canon.CobordismProgram.Chains.Proofs.Inner
import Canon.CobordismProgram.Chains.Proofs.Outer

/-!
# Extending over the stages

Over universal caps each outer cell extends uniquely from its old faces, so chains below an outer
stage extend to those up to it.  The inner stages are local and the other stages have no
components.  So maps in chosen components of straight walks and caps, which send every first grade
of an outer cell to its chosen components, extend to all chains.

## Main results

* `CobordismProgram.Chains.extendsOver_outer_stage`: the outer stages.
* `CobordismProgram.Chains.extendsOver_chains`: extension to all chains.
-/

open CategoryTheory Simplicial Opposite HigherCat
open Canon (mapSpace)
open CobordismLow
open CobordismLow.DimensionOne.Lists
open CobordismLow.DimensionOne.Cells (Parent)
open CobordismProgram.Walls (outerRegion outerOld outerOld_le outerClasses extendsOver_outerRegion
  Iic_apex_le outerFaces_mono)

noncomputable section

namespace CobordismProgram.Chains

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- A disjoint union extends, over the components restricting to chosen ones, when each summand
does. -/
theorem extendsOver_sigmaMap {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {ι : Type}
    {X Y : ι → Local.Diagram N} (f : ∀ i, X i ⟶ Y i)
    (T : ∀ i, Set (SSet.π₀ (mapSpace (X i) (Local.model C))))
    (h : ∀ i, Local.ExtendsOver C (T i) (f i)) :
    Local.ExtendsOver C {z | ∀ i, z ∈ Local.classesOver (Local.sigmaι i) (T i)}
      (Local.sigmaMap f) := by
  intro A B a _ u v e hv
  have hsq : ∀ i, Local.sigmaι i ≫ Local.sigmaMap f = f i ≫ Local.sigmaι i := fun _ ↦ rfl
  choose w hw₁ hw₂ using fun i ↦ h i a
    (u ≫ mapSpace.precomp (Local.sigmaι i) (Local.model C))
    (v ≫ mapSpace.precomp (Local.sigmaι i) (Local.model C)) (by
      rw [Category.assoc, ← Canon.mapSpace.precomp_comp, ← hsq, Canon.mapSpace.precomp_comp,
        reassoc_of% e]) fun b ↦ by
      rw [NatTrans.comp_app_apply]
      exact Local.mk_mem_classesOver.1 (hv b i)
  let L := Local.sigmaDesc fun i ↦ Canon.mapSpace.cotensorEquiv B (w i)
  refine ⟨(Canon.mapSpace.cotensorEquiv B).symm L,
    (Canon.mapSpace.cotensorEquiv A).injective (Local.sigma_hom_ext fun i ↦ ?_),
    (Canon.mapSpace.cotensorEquiv B).injective (Local.sigma_hom_ext fun i ↦ ?_)⟩
  · rw [Canon.mapSpace.cotensorEquiv_comp, Equiv.apply_symm_apply,
      ← Canon.mapSpace.cotensorEquiv_precomp, ← hw₁ i, Canon.mapSpace.cotensorEquiv_comp,
      ← Category.assoc]
    rfl
  · rw [Canon.mapSpace.cotensorEquiv_precomp, Equiv.apply_symm_apply,
      ← Canon.mapSpace.cotensorEquiv_precomp, ← hw₂ i, Canon.mapSpace.cotensorEquiv_precomp,
      ← Category.assoc, hsq i, Category.assoc]
    rfl

variable {T : Set (SSet.π₀ (mapSpace (stageClass capStages).sub.toDiagram (Local.model C)))}
  {n c : ℕ}

/-- **An outer stage extends** over components in which the first grades of its cells are
chosen. -/
theorem extendsOver_outer_stage (hC : IsSymmetricMonoidalComplete C) (hn : 2 ≤ n) (hc : 1 ≤ c)
    (hT : ∀ p : Parent n c (c + 1),
      T ⊆ Local.classesOver (outerCoreMap p) (outerClasses hC c)) :
    StagesExtend T (LowerSet.Iio (outerStage n c)) (LowerSet.Iic (outerStage n c)) := by
  intro h₀ h
  have hG := Local.isTarget_of_isSymmetricMonoidalComplete hC
  obtain ⟨b, sq⟩ := isPushout_outerCells hn hc
  have hcells := extendsOver_sigmaMap
    (fun _ : Parent n c (c + 1) ↦ Local.Sub.homOfLE (Local.part_mono (outerOld_le (c := c)))) _
    fun _ ↦ extendsOver_outerRegion hC hc
  have hclass : Local.ExtendsOver C
      (Local.classesOver (Local.Sub.homOfLE (AtomClass.sub_mono (stageClass_mono h₀))) T)
      (Local.Sub.homOfLE (AtomClass.sub_mono (below_le_outerClass n c))) := by
    refine Local.ExtendsOver.of_isPushout sq hcells fun z hz ↦ ?_
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective z
    refine Local.mk_mem_classesOver.2 fun p ↦ ?_
    have hy := Local.mk_mem_classesOver.1 (hT p (Local.mk_mem_classesOver.1 hz))
    refine Local.mk_mem_classesOver.2 (Local.mk_mem_classesOver.2 ?_)
    have e := congrArg (fun φ ↦ (mapSpace.precomp φ (Local.model C)).app (op ⦋0⦌) y)
      (show Local.Sub.homOfLE (Local.part_mono (outerFaces_mono (Iic_apex_le hc))) ≫
          Local.sigmaι (X := fun _ : Parent n c (c + 1) ↦ (Local.part (outerOld c)).toDiagram) p ≫
            Local.sigmaDesc (fun p ↦ outerOldMap hc p) =
        outerCoreMap p ≫ Local.Sub.homOfLE (AtomClass.sub_mono (stageClass_mono h₀)) from rfl)
    simp only [Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply] at e
    exact Eq.mpr (congrArg (fun t ↦ SSet.π₀.mk t ∈ outerClasses hC c) e) hy
  have hrest : Local.ExtendsOver C
      (Local.classesOver (Local.Sub.homOfLE (AtomClass.sub_mono (below_le_outerClass n c)))
        (Local.classesOver (Local.Sub.homOfLE (AtomClass.sub_mono (stageClass_mono h₀))) T))
      (Local.Sub.homOfLE (AtomClass.sub_mono (outerClass_le n c))) :=
    Local.ExtendsOver.of_isLocal hG (isLocal_closure (outerClass_le n c)
      (fun _ ↦ Or.inl fun l hl ↦ by simp at hl) fun _ hl ↦ Or.inr ⟨hl, Or.inl le_rfl⟩)
  have := hclass.comp hrest
  rwa [Local.Sub.homOfLE_comp] at this

/-- **Straight walks and caps extend to all chains** over components in which the first grades of
all outer cells are chosen. -/
theorem extendsOver_chains (hC : IsSymmetricMonoidalComplete C)
    (hT : ∀ (n c : ℕ) (p : Parent n c (c + 1)),
      T ⊆ Local.classesOver (outerCoreMap p) (outerClasses hC c)) :
    Local.ExtendsOver C T (stageClass capStages).sub.ι := by
  have hG := Local.isTarget_of_isSymmetricMonoidalComplete hC
  refine extendsOver_stages fun σ hσ ↦ ?_
  by_cases hcomp : ∃ (k : ℕ) (l : List (Crossing k Unit)), IsList l ∧ stage l = σ
  swap
  · intro h₀ h
    have hle : (stageClass (LowerSet.Iic σ)).sub ≤ (stageClass (LowerSet.Iio σ)).sub :=
      fun d _ z hz x hx l hl ↦ LowerSet.mem_Iio_iff.2 ((LowerSet.mem_Iic_iff.1
        (hz x hx l hl)).lt_of_ne
        fun e ↦ hcomp ⟨_, l, isList_of_mem_atoms hl, e⟩)
    have : IsIso (Local.Sub.homOfLE (AtomClass.sub_mono (stageClass_mono h))) :=
      ⟨Local.Sub.homOfLE hle, rfl, rfl⟩
    exact Local.ExtendsOver.of_isLocal hG (Local.isLocal_of_isIso _)
  obtain ⟨k, l, hl, rfl⟩ := hcomp
  obtain ⟨n, c, a, hn, ha, hs⟩ := (stage_cases hl).resolve_left hσ.not_ge
  rw [hs] at hσ ⊢
  obtain ⟨p, -⟩ := Parent.exists_of_stage hn hl hs
  rcases eq_or_lt_of_le ha with rfl | ha
  · obtain ⟨-, -, hne, hb⟩ := tail_spec p
    obtain ⟨s, r, hr⟩ := List.exists_cons_of_ne_nil hne
    have := hb s (hr ▸ List.mem_cons_self ..)
    exact extendsOver_outer_stage hC hn (by omega) (hT n c)
  · intro h₀ h
    exact Local.ExtendsOver.of_isLocal hG (isLocal_inner_stage hn (Nat.le_of_lt_succ ha))

end CobordismProgram.Chains

end
