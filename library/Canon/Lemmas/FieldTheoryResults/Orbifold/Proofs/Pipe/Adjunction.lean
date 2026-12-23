/-
The pipes are right adjoint to forgetting.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Stage
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.PipeObject

/-!
# Maps into a pipe

The morphisms of `C_A` from `X` into the pipe around `S` correspond naturally and linearly to
the maps `X ⟶ S` of `C`: such a map lifts through the inner line and then through the outer one,
and a morphism gives the map that the two loops extract.

## Main definitions

* `FieldTheoryResults.Orbifold.pipeLift`: the morphism of a map.
* `FieldTheoryResults.Orbifold.pipeHomEquiv`: the correspondence.

## Main results

* `FieldTheoryResults.Orbifold.pipeHomEquiv_naturality`: it is natural.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {X : D.CrossingObject} {S : C}

/-- The coaction from the left is linear. -/
theorem coLeft_linear {M : C} {l : D.A ⊗ M ⟶ M}
    (mul_l : μ[D.A] ▷ M ≫ l = (α_ D.A D.A M).hom ≫ D.A ◁ l ≫ l) :
    l ≫ coLeft l = D.A ◁ coLeft l ≫ (α_ D.A D.A M).inv ≫ μ[D.A] ▷ M := by
  rw [act_coLeft mul_l, coLeft_contraction]

/-- A map that absorbs, after a crossing, the contraction with a left action is linear for it. -/
theorem left_of_absorbed (i : Fin 2) {N : C} (Q : BimoduleStructure D.A D.A N) {q : X.X ⟶ N}
    (h : X.sigma i ≫ D.T ◁ q ≫ contraction (D.actAt i) Q.actLeft = X.sigma i ≫ D.T ◁ q) :
    D.A ◁ q ≫ Q.actLeft = X.bimodule.actLeft ≫ q := by
  let q' := coLeft X.bimodule.actLeft ≫ D.A ◁ q ≫ Q.actLeft
  have hq : D.A ◁ q' ≫ Q.actLeft = X.bimodule.actLeft ≫ q' := by
    simp only [q', MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% coLeft_linear X.bimodule.mul_actLeft, ← whisker_exchange_assoc,
      Q.mul_actLeft, associator_naturality_right_assoc, Iso.inv_hom_id_assoc]
  have e : X.above i ≫ D.T ◁ q ≫ contraction (D.actAt i) Q.actLeft = X.above i ≫ D.T ◁ q' := by
    have b := contraction_balanced (D.actAt_mul i) Q.mul_actLeft
    have n := contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp) hq
    rw [id_tensorHom] at n
    change contraction (D.actAt i) X.bimodule.actLeft ≫ _ =
      contraction (D.actAt i) X.bimodule.actLeft ≫ _
    rw [← n]
    conv_lhs => rw [← coLeft_contraction (D.actAt i) X.bimodule.actLeft]
    simp only [q', MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc, b, ← associator_inv_naturality_right_assoc,
      Iso.inv_hom_id_assoc]
  have : q = q' := by
    refine eq_of_sigma i ?_
    rw [← h, ← X.sigma_above_assoc, e, X.sigma_above_assoc]
  rw [this, hq]

/-- A map is a morphism of `C_A` when it is linear and commutes with the weightless crossings. -/
theorem tau_comm_of_sigma {Y : D.CrossingObject} {f : X.X ⟶ Y.X} (i : Fin 2)
    (h : f ▷ D.T ≫ Y.sigma i = X.sigma i ≫ D.T ◁ f) :
    f ▷ D.T ≫ Y.tau i = X.tau i ≫ D.T ◁ f := by
  rw [← cancel_epi (X.X ◁ D.leftWeight.hom), ← cancel_mono ((D.sheetWeight i).hom ▷ Y.X)]
  simp only [sigma, SpecialOrbifoldDatum.weighted, Category.assoc] at h ⊢
  rw [whisker_exchange_assoc, h, whisker_exchange]

/-- A map into the inner strands under a crossing beside the crossing of the outer line. -/
theorem pipe_snd_iff {q : X.X ⟶ innerPipe D S} :
    stageLift 0 q ▷ D.T ≫ pipeCross D S 1 = X.sigma 1 ≫ D.T ◁ stageLift 0 q ↔
      X.X ◁ D.vertex ≫ (α_ X.X D.T D.T).inv ≫ X.sigma 0 ▷ D.T ≫ (α_ D.T X.X D.T).hom ≫
          D.T ◁ (q ▷ D.T ≫ innerCross D S) ≫ (α_ D.T D.T _).inv ≫
            D.vertexBar ▷ innerPipe D S =
        X.X ◁ D.vertex ≫ (α_ X.X D.T D.T).inv ≫ X.sigma 0 ▷ D.T ≫ (α_ D.T X.X D.T).hom ≫
          D.T ◁ (X.sigma 1 ≫ D.T ◁ q) ≫ (α_ D.T D.T _).inv ≫
            D.vertexBar ▷ innerPipe D S := by
  have e : X.X ◁ D.vertex ≫ (α_ X.X D.T D.T).inv ≫ X.sigma 0 ▷ D.T ≫ (α_ D.T X.X D.T).hom ≫
      D.T ◁ (X.sigma 1 ≫ D.T ◁ q) ≫ (α_ D.T D.T _).inv ≫ D.vertexBar ▷ innerPipe D S =
      dblCross (X.sigma 1) (X.sigma 0) ≫ (D.T ⊗ D.T) ◁ q := by
    rw [← X.contraction_dblCross 1 0, ← D.vertex_vertexBar,
      MonoidalCategory.whiskerLeft_comp X.X, Category.assoc, Category.assoc,
      ← reassoc_of% X.dblCross_slide_snd, ← whisker_exchange]
    simp [dblCross]
  rw [e]
  refine (open_cross_iff (Equiv.symm_apply_apply _ _)).trans ?_
  rw [← cancel_epi (α_ X.X D.T D.T).inv, ← cancel_mono (α_ D.T D.T (innerPipe D S)).inv]
  refine iff_of_eq (congr_arg₂ Eq ?_ ?_)
  · simp [crossPair]
  · simp [dblCross]

/-- A map with the crossing of a part absorbs its gluing. -/
theorem absorb_of_cross (i : Fin 2) {N : C} {f : X.X ⟶ N} {e : N ⟶ N}
    {t : N ⊗ D.T ⟶ D.T ⊗ N} (ht : t ≫ D.T ◁ e = t)
    (h : f ▷ D.T ≫ t = X.sigma i ≫ D.T ◁ f) : f ≫ e = f := by
  refine eq_of_sigma i ?_
  rw [MonoidalCategory.whiskerLeft_comp, ← reassoc_of% h, ht, h]

variable [IsIdempotentComplete C]

/-- A lift through both lines has the crossings of a pipe and absorbs its gluings. -/
theorem stageLift_pipe (p : X.X ⟶ S) :
    (∀ i, stageLift 0 (stageLift 1 p) ▷ D.T ≫ pipeCross D S i =
        X.sigma i ≫ D.T ◁ stageLift 0 (stageLift 1 p)) ∧
      stageLift 0 (stageLift 1 p) ≫ pipeProj D S ≫ pipeIncl D S =
        stageLift 0 (stageLift 1 p) := by
  have hc₀ : stageLift 0 (stageLift (X := X) 1 p) ▷ D.T ≫ pipeCross D S 0 =
      X.sigma 0 ≫ D.T ◁ stageLift 0 (stageLift 1 p) := stageLift_cross 0 _
  have hc₁ : stageLift 0 (stageLift (X := X) 1 p) ▷ D.T ≫ pipeCross D S 1 =
      X.sigma 1 ≫ D.T ◁ stageLift 0 (stageLift 1 p) := by
    refine pipe_snd_iff.2 ?_
    rw [show stageLift 1 p ▷ D.T ≫ innerCross D S = X.sigma 1 ≫ D.T ◁ stageLift 1 p from
      stageLift_cross 1 p]
  refine ⟨Fin.forall_fin_two.2 ⟨hc₀, hc₁⟩, ?_⟩
  rw [pipeProj_incl, reassoc_of% absorb_of_cross 0 (partSlide_pipe D S).fst.above hc₀,
    absorb_of_cross 1 (partSlide_pipe D S).snd.above hc₁]

/-- The morphism into a pipe of a map into its core. -/
def pipeLift (p : X.X ⟶ S) : X ⟶ pipeObject D S :=
  let h : X.X ⟶ pipeStrands D S := stageLift 0 (stageLift 1 p)
  have hl : D.A ◁ h ≫ (pipeBimodule D S).actLeft = X.bimodule.actLeft ≫ h := stageLift_left 0 _
  have hr : h ▷ D.A ≫ (pipeBimodule D S).actRight = X.bimodule.actRight ≫ h :=
    stageLift_right 0 _
  have hc : ∀ i, h ▷ D.T ≫ pipeCross D S i = X.sigma i ≫ D.T ◁ h := (stageLift_pipe p).1
  have hE : h ≫ pipeProj D S ≫ pipeIncl D S = h := (stageLift_pipe p).2
  ⟨h ≫ pipeProj D S,
    by
      change D.A ◁ (h ≫ pipeProj D S) ≫
        D.A ◁ pipeIncl D S ≫ (pipeBimodule D S).actLeft ≫ pipeProj D S = _
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, hE, reassoc_of% hl]
      rfl,
    by
      change (h ≫ pipeProj D S) ▷ D.A ≫
        pipeIncl D S ▷ D.A ≫ (pipeBimodule D S).actRight ≫ pipeProj D S = _
      rw [← comp_whiskerRight_assoc, Category.assoc, hE, reassoc_of% hr]
      rfl,
    fun i => by
      refine tau_comm_of_sigma i ?_
      have e : (h ≫ pipeProj D S) ▷ D.T ≫
          pipeIncl D S ▷ D.T ≫ pipeCross D S i ≫ D.T ◁ pipeProj D S =
          X.sigma i ≫ D.T ◁ (h ≫ pipeProj D S) := by
        rw [← comp_whiskerRight_assoc, Category.assoc, hE, MonoidalCategory.whiskerLeft_comp,
          reassoc_of% hc i]
      exact (congrArg (fun z => (h ≫ pipeProj D S) ▷ D.T ≫ z) (pipeObject_sigma D S i)).trans e⟩

/-- The strands of the morphism of a map. -/
theorem pipeLift_incl (p : X.X ⟶ S) :
    (pipeLift p).1 ≫ pipeIncl D S = stageLift 0 (stageLift 1 p) := by
  exact (Category.assoc _ _ _).trans (stageLift_pipe p).2

/-- A morphism into a pipe is lifted from the map that its loops extract. -/
theorem stageLift_extract_pipe (f : X ⟶ pipeObject D S) :
    stageLift 0 (stageLift 1 (stageExtract 1 (stageExtract 0 (f.1 ≫ pipeIncl D S)))) =
      f.1 ≫ pipeIncl D S := by
  have hP := partSlide_pipe D S
  obtain ⟨i₀, i₁⟩ := hP.incl_idem (pipeIncl_proj D S) (pipeProj_incl D S)
  obtain ⟨v, v₁, v₂, v₃⟩ := f
  change X.X ⟶ pipeCarrier D S at v
  change stageLift 0 (stageLift 1 (stageExtract 1 (stageExtract 0 (v ≫ pipeIncl D S)))) =
    v ≫ pipeIncl D S
  let h : X.X ⟶ pipeStrands D S := v ≫ pipeIncl D S
  have h₀ : h ≫ pipeGlue D S 0 = h := by simp [h, i₀]
  have h₁ : h ≫ pipeGlue D S 1 = h := by simp [h, i₁]
  have hl : D.A ◁ h ≫ (pipeBimodule D S).actLeft = X.bimodule.actLeft ≫ h := by
    change D.A ◁ (v ≫ pipeIncl D S) ≫ _ = _ ≫ v ≫ pipeIncl D S
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      retract_incl_left (pipeBimodule D S) (pipeIncl_proj D S)
        (hP.product_left (pipeProj_incl D S))]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pipeIncl D S) v₁).trans
      (Category.assoc _ _ _))
  have hr : h ▷ D.A ≫ (pipeBimodule D S).actRight = X.bimodule.actRight ≫ h := by
    change (v ≫ pipeIncl D S) ▷ D.A ≫ _ = _ ≫ v ≫ pipeIncl D S
    rw [comp_whiskerRight, Category.assoc,
      retract_incl_right (pipeBimodule D S) (pipeIncl_proj D S)
        (hP.product_right (pipeProj_incl D S))]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pipeIncl D S) v₂).trans
      (Category.assoc _ _ _))
  have hc : ∀ i, h ▷ D.T ≫ pipeCross D S i = X.sigma i ≫ D.T ◁ h := by
    intro i
    have e₀ : v ▷ D.T ≫ pipeIncl D S ▷ D.T ≫ pipeCross D S i ≫ D.T ◁ pipeProj D S =
        X.sigma i ≫ D.T ◁ v :=
      (congrArg (fun z => v ▷ D.T ≫ z) (pipeObject_sigma D S i).symm).trans
        (sigma_naturality (X := X) (Y := pipeObject D S) ⟨v, v₁, v₂, v₃⟩ i)
    have e := congrArg (fun z => z ≫ D.T ◁ pipeIncl D S) e₀
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, pipeProj_incl,
      ← comp_whiskerRight_assoc] at e
    refine Eq.trans ?_ e
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% hP.fst.above,
        ← hP.commute_crossing.2, ← comp_whiskerRight_assoc, h₁]
    · rw [hP.idem_comm, MonoidalCategory.whiskerLeft_comp, reassoc_of% hP.snd.above,
        ← hP.commute_crossing.1, ← comp_whiskerRight_assoc, h₀]
  let q := stageExtract 0 h
  have hq : stageLift 0 q = h :=
    stageLift_extract 0 hl hr (by simpa [pipeGlue, glue, passBimodule, dualBimodule, sheetBimodule] using h₀) (hc 0)
  let J := innerBimodule D S
  let U : C := (D.Tᘁ : C)
  let aI := contraction (D.actAt 0) J.actLeft
  have hP₁ : pipeGlue D S 1 = glue (pairBimodule (D.sheetBimodule 0) J)
      (dualBimodule D (D.sheetBimodule 0))
      (glue (D.sheetBimodule 0) J (𝟙 D.T) (innerGlue D S)) (𝟙 _) := rfl
  have cI : aI ≫ aI = aI := contraction_comp D.comul_mul (D.actAt_one 0) (D.actAt_mul 0)
    (contraction_isBalanced (D.actAt_mul 0) J.mul_actLeft)
  have hI : h ≫ aI ▷ U = h := by
    have c := whiskerRight_contraction_comm (P := pairBimodule (D.sheetBimodule 0) J)
      (Q := dualBimodule D (D.sheetBimodule 0)) (e := aI)
      (contraction_actSecondRight_comm (D.sheetBimodule 0) J)
    conv_lhs => rw [← h₁, hP₁]
    conv_rhs => rw [← h₁, hP₁]
    simp only [glue, MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
      comp_whiskerRight, Category.assoc]
    rw [← c, ← comp_whiskerRight_assoc (contraction _ _) aI]
    change h ≫ _ ≫ (aI ≫ aI) ▷ U ≫ _ = _
    rw [cI]
    rfl
  have ql : D.A ◁ q ≫ J.actLeft = X.bimodule.actLeft ≫ q := by
    refine left_of_absorbed 0 J ?_
    refine (tensorRightHomEquiv X.X D.T U (D.T ⊗ innerPipe D S)).injective ?_
    rw [← Category.assoc (X.sigma 0), tensorRightHomEquiv_naturality]
    exact (congrArg (· ≫ aI ▷ U) hq).trans (hI.trans hq.symm)
  have qr : q ▷ D.A ≫ J.actRight = X.bimodule.actRight ≫ q := by
    have he : h ≫ contraction (pairBimodule (D.sheetBimodule 0) J).actRight
        (dualBimodule D (D.sheetBimodule 0)).actLeft = h := by
      conv_rhs => rw [← h₁]
      conv_lhs => rw [← h₁]
      rw [hP₁]
      simp only [glue, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc]
      rw [contraction_comp D.comul_mul (pairBimodule (D.sheetBimodule 0) J).actRight_one
        (pairBimodule (D.sheetBimodule 0) J).actRight_mul
        (contraction_isBalanced (pairBimodule (D.sheetBimodule 0) J).actRight_mul
          (dualBimodule D (D.sheetBimodule 0)).mul_actLeft)]
    have e := open_sheet D (D.actAt_mul 0)
      (pairBimodule (D.sheetBimodule 0) J).actRight_mul rfl he
    rw [show (tensorRightHomEquiv X.X D.T U (D.T ⊗ innerPipe D S)).symm h =
      X.sigma 0 ≫ D.T ◁ q by rw [← hq]; exact Equiv.symm_apply_apply _ _] at e
    refine eq_of_sigma_whisker 0 ?_
    rw [reassoc_of% (X.isCrossing_sigma 0).right] at e
    simp only [pairBimodule, actSecondRight, comp_whiskerRight, Category.assoc] at e
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp] at e
    exact e.symm
  have qc : q ▷ D.T ≫ innerCross D S = X.sigma 1 ≫ D.T ◁ q := by
    have e := pipe_snd_iff.1 (show stageLift 0 q ▷ D.T ≫ _ = _ by rw [hq]; exact hc 1)
    let F : (X.X ⊗ D.T ⟶ D.T ⊗ innerPipe D S) →
        (X.X ⊗ (D.T ⊗ D.T) ⟶ (D.T ⊗ D.T) ⊗ innerPipe D S) := fun H =>
      (α_ X.X D.T D.T).inv ≫ X.sigma 0 ▷ D.T ≫ (α_ D.T X.X D.T).hom ≫ D.T ◁ H ≫
        (α_ D.T D.T _).inv
    have strip : ∀ H, X.below ≫ H = H →
        actFirstLeft X.bimodule.actLeft D.T ≫ H =
          D.A ◁ H ≫ actFirstLeft D.bimodule.actLeft (innerPipe D S) →
        X.X ◁ contraction (D.actAt 0) D.bimodule.actLeft ≫ F H ≫
          contraction (D.actAt 0) D.bimodule.actLeft ▷ innerPipe D S = F H := by
      intro H hb hH
      have n := contraction_natural (f := 𝟙 D.T) (r := D.actAt 0) (r' := D.actAt 0) (by simp)
        hH.symm
      rw [id_tensorHom, contraction_actFirstLeft, contraction_actFirstLeft] at n
      simp only [Category.assoc] at n
      have n' : D.T ◁ H ≫ (α_ D.T D.T (innerPipe D S)).inv ≫
          contraction (D.actAt 0) D.bimodule.actLeft ▷ innerPipe D S =
          (α_ D.T X.X D.T).inv ≫ X.above 0 ▷ D.T ≫ (α_ D.T X.X D.T).hom ≫ D.T ◁ H ≫
            (α_ D.T D.T (innerPipe D S)).inv := by
        rw [← cancel_mono (α_ D.T D.T (innerPipe D S)).hom]
        simpa using n
      simp only [F, Category.assoc]
      rw [reassoc_of% X.contraction_sigma 0, Iso.inv_hom_id_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hb, n', Iso.hom_inv_id_assoc,
        ← comp_whiskerRight_assoc, X.sigma_above]
    have b₁ : X.below ≫ q ▷ D.T ≫ innerCross D S = q ▷ D.T ≫ innerCross D S := by
      have n := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
        (l' := D.bimodule.actLeft) qr (by simp)
      rw [tensorHom_id] at n
      rw [← reassoc_of% n, (isPartCrossing_inner D S).crossing.below_comp]
    have l₁ : actFirstLeft X.bimodule.actLeft D.T ≫ q ▷ D.T ≫ innerCross D S =
        D.A ◁ (q ▷ D.T ≫ innerCross D S) ≫ actFirstLeft D.bimodule.actLeft _ := by
      rw [← actFirstLeft_natural_fst_assoc ql, (isPartCrossing_inner D S).crossing.left,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have l₂ : actFirstLeft X.bimodule.actLeft D.T ≫ X.sigma 1 ≫ D.T ◁ q =
        D.A ◁ (X.sigma 1 ≫ D.T ◁ q) ≫ actFirstLeft D.bimodule.actLeft _ := by
      rw [reassoc_of% (X.isCrossing_sigma 1).left, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, actFirstLeft_natural_snd]
    have e' := congrArg (fun z => X.X ◁ D.vertexBar ≫ z ≫ D.vertex ▷ innerPipe D S) e
    simp only [Category.assoc] at e'
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight, D.vertexBar_vertex,
      ← MonoidalCategory.whiskerLeft_comp_assoc, D.vertexBar_vertex] at e'
    have a := strip _ b₁ l₁
    have b := strip _ (X.below_sigma_assoc 1 _) l₂
    simp only [F, Category.assoc] at a b
    rw [a, b, cancel_epi] at e'
    refine eq_of_sigma_whisker 0 ?_
    simpa using congrArg (fun z => z ≫ (α_ D.T D.T (innerPipe D S)).hom) e'
  have qe : q ≫ innerGlue D S = q :=
    absorb_of_cross 1 (isPartCrossing_inner D S).above qc
  have hp : stageLift 1 (stageExtract 1 q) = q :=
    stageLift_extract 1 ql qr (by simpa [innerGlue, glue, passBimodule, dualBimodule, sheetBimodule] using qe) qc
  change stageLift 0 (stageLift 1 (stageExtract 1 q)) = h
  rw [hp, hq]

variable (D S) in
/-- **The morphisms into a pipe are the maps into its core.** -/
def pipeHomEquiv (X : D.CrossingObject) : (X ⟶ pipeObject D S) ≃ₗ[k] (X.X ⟶ S) where
  toFun f := stageExtract 1 (stageExtract 0 (f.1 ≫ pipeIncl D S))
  map_add' f g := by
    change stageExtract 1 (stageExtract 0 ((f.1 + g.1) ≫ pipeIncl D S)) = _
    exact (congrArg (fun z => stageExtract 1 (stageExtract 0 z))
      (Preadditive.add_comp _ _ _ f.1 g.1 (pipeIncl D S))).trans
      ((congrArg (stageExtract 1) (stageExtract_add 0 _ _)).trans (stageExtract_add 1 _ _))
  map_smul' c f := by
    change stageExtract 1 (stageExtract 0 ((c • f.1) ≫ pipeIncl D S)) = _
    exact (congrArg (fun z => stageExtract 1 (stageExtract 0 z))
      (Linear.smul_comp _ _ _ c f.1 (pipeIncl D S))).trans
      ((congrArg (stageExtract 1) (stageExtract_smul 0 c _)).trans (stageExtract_smul 1 c _))
  invFun p := pipeLift p
  left_inv f := by
    refine Subtype.ext ?_
    change stageLift 0 (stageLift 1 _) ≫ pipeProj D S = f.1
    rw [stageLift_extract_pipe]
    exact (Category.assoc _ _ _).trans
      ((congrArg (f.1 ≫ ·) (pipeIncl_proj D S)).trans (Category.comp_id _))
  right_inv p := by
    change stageExtract 1 (stageExtract 0 ((pipeLift p).1 ≫ pipeIncl D S)) = p
    rw [pipeLift_incl, stageExtract_lift, stageExtract_lift]

/-- **The correspondence is natural.** -/
theorem pipeHomEquiv_naturality {Y : D.CrossingObject} (u : X ⟶ Y) (f : Y ⟶ pipeObject D S) :
    pipeHomEquiv D S X (u ≫ f) = u.1 ≫ pipeHomEquiv D S Y f := by
  change stageExtract 1 (stageExtract 0 ((u.1 ≫ f.1) ≫ pipeIncl D S)) =
    u.1 ≫ stageExtract 1 (stageExtract 0 (f.1 ≫ pipeIncl D S))
  exact ((congrArg (fun z => stageExtract 1 (stageExtract 0 z)) (Category.assoc _ _ _)).trans
    (congrArg (stageExtract 1) (stageExtract_natural 0 u _))).trans (stageExtract_natural 1 u _)

end FieldTheoryResults.Orbifold

end
