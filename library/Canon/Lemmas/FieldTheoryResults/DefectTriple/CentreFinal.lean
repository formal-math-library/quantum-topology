/-
Centres are final over the ∞-groupoid of algebras.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.AlgebraFamilies
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CentreSection

/-!
# Centres as final values of a section

The actions over the ∞-groupoid of algebras form a coCartesian fibration over it, with the
actions on one algebra as fibre.  So a family of centres is a section with values final over the
∞-groupoid (Lurie, *Higher topos theory*, 2.4.4.9).

## Main results

* `FieldTheoryResults.DefectTriple.isFinalOver_of_isCentre`: the finality.
* `FieldTheoryResults.DefectTriple.exists_final_section`: the section, from centres of the single algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E V : SSet.{u}} {p : E ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

variable [IsSymmetricMonoidal q]

variable (p q) in
/-- The actions over the ∞-groupoid of algebras form a coCartesian fibration over it. -/
theorem isCoCartesianFibration_actions :
    IsCoCartesianFibration (pullback.snd (restrictToModuleColour p q)
      (InfinityCat.core (FunTensor p q : SSet.{u})).ι) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have : Mono (moduleInclusion.{u} E) :=
    ((SplitMono.mk (snd _ _) (lift_snd _ _) : SplitMono (moduleInclusion E))).mono
  have : KanComplex (InfinityCat.core (FunTensor p q : SSet.{u}) : SSet.{u}) :=
    kanComplex_core_of_innerHorns _
  exact isCoCartesianFibration_restrict (q := q) (K := InfinityCat.core (FunTensor p q : SSet.{u}))
    (moduleInclusion E) _ _
    (fun x y hxy (hx : ∀ (e : (nerve ModuleFamily.{u}) _⦋1⦌) (e' : E _⦋1⦌),
      IsCoCartesianEdge moduleEnvelope e → IsCoCartesianEdge p e' →
        IsCoCartesianEdge q (((homVertexEquiv _ V).symm x).app _ (e, e'))) e e' he he' =>
      (hxy.isCoCartesianEdge_app_iff hq (e, e')).1 (hx e e' he he')) (InfinityCat.core _).ι

/-- A centre is final over the ∞-groupoid of algebras. -/
theorem isFinalOver_of_isCentre
    (z : (pullback (restrictToModuleColour p q)
      (InfinityCat.core (FunTensor p q : SSet.{u})).ι : SSet.{u}) _⦋0⦌)
    {B : (InfinityCat.core (FunTensor p q : SSet.{u}) : SSet.{u}) _⦋0⦌}
    (hB : (pullback.snd (restrictToModuleColour p q)
      (InfinityCat.core (FunTensor p q : SSet.{u})).ι).app _ z = B) (Z : (algebraActions p q B.1 : SSet.{u}) _⦋0⦌)
    (hZ : IsCentre p q B.1 Z) (hz : ((pullback.fst (restrictToModuleColour p q)
      (InfinityCat.core (FunTensor p q : SSet.{u})).ι).app _ z).1 = Z.1) :
    IsFinalOver (pullback.snd (restrictToModuleColour p q)
      (InfinityCat.core (FunTensor p q : SSet.{u})).ι) z := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have : KanComplex (InfinityCat.core (FunTensor p q : SSet.{u}) : SSet.{u}) :=
    kanComplex_core_of_innerHorns _
  let π := pullback.snd (restrictToModuleColour p q)
    (InfinityCat.core (FunTensor p q : SSet.{u})).ι
  let a := pullback.fst (restrictToModuleColour p q)
    (InfinityCat.core (FunTensor p q : SSet.{u})).ι
  let w : (fibre π B : SSet.{u}) _⦋0⦌ := ⟨z, (vertex_mem_fibre_iff π B _).2 hB⟩
  suffices h : IsStronglyFinal w from
    (isCoCartesianFibration_actions p q).isFinalOver_of_isStronglyFinal_fibre (z := w) h
  intro n σ hσ
  let g : (∂Δ[n + 1] : SSet.{u}) ⟶ (ihom (nerve ModuleFamily.{u} ⊗ E)).obj V :=
    σ ≫ (fibre π B).ι ≫ a ≫ (FunBitensor moduleEnvelope p q).ι
  have ha : a ≫ (FunBitensor moduleEnvelope p q).ι ≫ (pre (moduleInclusion E)).app V =
      π ≫ (InfinityCat.core _).ι ≫ (FunTensor p q).ι := by
    rw [← restrictToModuleColour_ι]
    exact pullback.condition_assoc _
  have hg : Subcomplex.range g ≤ algebraActions p q B.1 := by
    refine le_inf ?_ (range_le_fibre _ _ _ ?_)
    · rintro Δ _ ⟨y, rfl⟩
      exact ((σ ≫ (fibre π B).ι ≫ a).app Δ y).2
    · simp only [g, Category.assoc, ha]
      rw [reassoc_of% fibre_ι_comp, const_comp]
      exact comp_const _ _
  have := quasicategory_algebraActions p q B.1
  obtain ⟨τ, hτ⟩ := (isStronglyFinal_iff_isHomTerminal Z).2 hZ n (Subcomplex.lift g hg)
    (Subtype.ext ((congrArg (fun y => (a.app _ y.1).1) hσ).trans hz))
  let τ₀ : Δ[n + 1] ⟶ (FunBitensor moduleEnvelope p q : SSet.{u}) :=
    τ ≫ Subcomplex.homOfLE inf_le_left
  let τ₁ : Δ[n + 1] ⟶ pullback (restrictToModuleColour p q)
      (InfinityCat.core (FunTensor p q : SSet.{u})).ι :=
    pullback.lift τ₀ (SSet.const B) (by
      rw [← cancel_mono (FunTensor p q).ι, Category.assoc,
        restrictToModuleColour_ι]
      refine (congrArg (τ ≫ ·) ((congrArg (Subcomplex.homOfLE (inf_le_right :
        algebraActions p q B.1 ≤ _) ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))).trans ?_
      simp only [const_comp]
      rfl)
  refine ⟨Subcomplex.lift τ₁ (range_le_fibre _ _ _ (pullback.lift_snd _ _ _)), ?_⟩
  rw [← cancel_mono (fibre π B).ι, Category.assoc, Subcomplex.lift_ι]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ← cancel_mono (FunBitensor moduleEnvelope p q).ι]
    ext Δ y
    exact congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ (algebraActions p q B.1 : SSet.{u}) =>
      (φ.app Δ y).1) hτ
  · rw [Category.assoc, pullback.lift_snd, comp_const, Category.assoc, fibre_ι_comp, comp_const]

/-- **Centres of the single algebras give a section of the actions with final values.** -/
theorem exists_final_section (hZ : ∀ B : (FunTensor p q : SSet.{u}) _⦋0⦌,
    ∃ Z : (algebraActions p q B : SSet.{u}) _⦋0⦌, IsCentre p q B Z) :
    ∃ σ : (InfinityCat.core (FunTensor p q : SSet.{u}) : SSet.{u}) ⟶
        pullback (restrictToModuleColour p q) (InfinityCat.core (FunTensor p q : SSet.{u})).ι,
      σ ≫ pullback.snd _ _ = 𝟙 _ ∧
      (∀ B, IsFinalOver (pullback.snd _ _) (σ.app _ B)) ∧
      ∀ B : (InfinityCat.core (FunTensor p q : SSet.{u}) : SSet.{u}) _⦋0⦌,
        ∃ h : ((σ ≫ pullback.fst _ _ ≫ (FunBitensor moduleEnvelope p q).ι).app _ B) ∈
          (algebraActions p q B.1).obj _, IsCentre p q B.1 ⟨_, h⟩ := by
  obtain ⟨S, hS, hSι, hSc⟩ := exists_centre_section p q hZ
  let σ := pullback.lift (f := restrictToModuleColour p q) (Subcomplex.lift S hS) (𝟙 _) (by
    rw [← cancel_mono (FunTensor p q).ι, Category.assoc,
      restrictToModuleColour_ι,
      Category.id_comp, ← hSι]
    rfl)
  have hσS : σ ≫ pullback.fst _ _ ≫ (FunBitensor moduleEnvelope p q).ι = S := by
    rw [pullback.lift_fst_assoc, Subcomplex.lift_ι]
  have hσ : σ ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
  refine ⟨σ, hσ, fun B => ?_, fun B => by rw [hσS]; exact hSc B⟩
  obtain ⟨h, hB⟩ := hSc B
  refine isFinalOver_of_isCentre (σ.app _ B) ?_ ⟨_, h⟩ hB ?_
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋0⦌)) B
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hσS (op ⦋0⦌)) B

end FieldTheoryResults.DefectTriple

end
