import Canon.Lemmas.ChainFactorization.HochschildCentres
import Canon.Lemmas.FurtherTheory.DefectTriples.CoCartesianPairsRight
import Canon.Lemmas.FurtherTheory.SetCentres.TwoCentres
import Canon.Lemmas.InfinityCat.CatLimits.FullPartLimits
import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent

/-!
# Higher Hochschild cohomology is the centre

A functor of intervals and cubes that is symmetric monoidal in each variable is determined by its
values on single intervals and single cubes.  So higher Hochschild cohomology takes an algebra over
the little cubes to its centre.

## Main results

* `ChainFactorization.IsHigherHochschildCohomology.isHigherCentre`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  InfinityCat FactorizationHomology
open SSet

noncomputable section

namespace ChainFactorization

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {d : ℕ}

/-- If every object splits towards a part, functors that keep the splittings are naturally
equivalent as soon as they are so on the part. -/
theorem areNaturallyEquivalentOver_of_part {W W₁ S V : SSet.{u}} [Quasicategory S] {q : V ⟶ S}
    (hq : IsCoCartesianFibration q) {j : W₁ ⟶ W} {σ : W ⟶ W₁} {H : W ⊗ Δ[1] ⟶ W}
    (hσ : ι₀ ≫ H = σ ≫ j) (hH : ι₁ ≫ H = 𝟙 W) {F G : W ⟶ V}
    (hF : ∀ w, IsCoCartesianEdge q (F.app _ (yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ H))))
    (hG : ∀ w, IsCoCartesianEdge q (G.app _ (yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ H))))
    (hFG : F ≫ q = G ≫ q) (h : AreNaturallyEquivalentOver q (j ≫ F) (j ≫ G)) :
    AreNaturallyEquivalentOver q F G := by
  have key := hq.areNaturallyEquivalentOver_ends (H ≫ F) (H ≫ G)
    (by rw [Category.assoc, Category.assoc, hFG])
    (fun w => by
      rw [← Category.assoc, yonedaEquiv_comp]
      exact hF w)
    (fun w => by
      rw [← Category.assoc, yonedaEquiv_comp]
      exact hG w)
    (by
      rw [← Category.assoc, ← Category.assoc, hσ, Category.assoc, Category.assoc]
      exact CatTransfer.areNaturallyEquivalentOver_comp_left σ h)
  rwa [← Category.assoc, ← Category.assoc, hH, Category.id_comp, Category.id_comp] at key

/-- A map of two variables that is coCartesian in each variable is coCartesian on pairs. -/
theorem isCoCartesianEdge_app_of_each {C D : SSet.{u}} (hq : InnerFibration q) (G : C ⊗ D ⟶ V)
    (e : C _⦋1⦌) (e' : D _⦋1⦌)
    (h₁ : IsCoCartesianEdge q (G.app _ (e, D.σ 0 (D.δ 1 e'))))
    (h₂ : IsCoCartesianEdge q (G.app _ (C.σ 0 (C.δ 0 e), e'))) :
    IsCoCartesianEdge q (G.app _ (e, e')) := by
  let t : (C ⊗ D) _⦋2⦌ := (C.σ 1 e, D.σ 0 e')
  have t₂ : (C ⊗ D).δ 2 t = (e, D.σ 0 (D.δ 1 e')) :=
    Prod.ext (δ_comp_σ_succ_apply (S := C) 1 e)
      (δ_comp_σ_of_gt_apply (S := D) (i := (1 : Fin 2)) (j := 0) (by decide) e')
  have t₁ : (C ⊗ D).δ 1 t = (e, e') :=
    Prod.ext (δ_comp_σ_self_apply (S := C) 1 e) (δ_comp_σ_succ_apply (S := D) 0 e')
  have t₀ : (C ⊗ D).δ 0 t = (C.σ 0 (C.δ 0 e), e') :=
    Prod.ext (δ_comp_σ_of_le_apply (S := C) (i := (0 : Fin 2)) (j := 0) (by decide) e)
      (δ_comp_σ_self_apply (S := D) 0 e')
  have ht := IsCoCartesianEdge.comp_triangle hq (G.app _ t)
  rw [← δ_naturality_apply, ← δ_naturality_apply, ← δ_naturality_apply, t₀, t₁, t₂] at ht
  exact ht h₁ h₂

/-- **Higher Hochschild cohomology is the centre**: it takes each algebra over the little cubes to a
centre of it. -/
theorem IsHigherHochschildCohomology.isHigherCentre
    {HC : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶
      (core (FunTensor (cubeFamilies.proj.{u} (d + 1)) q : SSet.{u}) : SSet.{u})}
    (h : IsHigherHochschildCohomology q d HC)
    (B : (core (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) _⦋0⦌) :
    IsHigherCentre q d B.1 (HC.app _ B).1 := by
  have hq : IsCoCartesianFibration q := h.1.1
  have := hq.1
  obtain ⟨-, S, -, hB, hE⟩ := isHigherHochschildCohomology_iff.1 h
  obtain ⟨⟨hm, hfin⟩, -⟩ := hB B
  obtain ⟨i, hi, hie⟩ := FieldTheoryResults.DefectTriple.exists_cubeModules_isEquivalence hq B.1
  have := hie.2.1
  let s : (fibre (moduleBifunctors.module (singleCubesProj.{u} d) q)
    ((littleCubesPart q d).app _ B) : SSet.{u}) _⦋0⦌ := ⟨S.app _ B, hm⟩
  obtain ⟨G, -, K, K₀, K₁, hK⟩ := hie.2.2
  have hk := isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ K)))
    (f' := componentEdge K K₀ K₁ s) (component_eq_app_σ K s) (hK s)
  have hF : IsCentre (cubeFamilies.proj.{u} d) q B.1 (G.app _ s) := by
    refine (hie.isHomTerminal_app_iff _).1 ?_
    obtain ⟨I⟩ := hk.nonempty_invStruct
    exact (isStronglyFinal_iff_isHomTerminal _).1 (isStronglyFinal_of_isInvertibleEdge
      ((isStronglyFinal_iff_isHomTerminal _).2 hfin) (e := I.inv)
      (CoreKan.isInvertibleEdge_of_invStruct ⟨_, I.invHomId, I.homInvId⟩))
  refine ⟨G.app _ s, hF, ?_⟩
  let m := (fibre (moduleBifunctors.module (singleCubesProj.{u} d) q)
    ((littleCubesPart q d).app _ B)).ι ≫ (moduleBifunctors (singleCubesProj.{u} d) q).ι
  have hmq : m ≫ (ihom _).map q = SSet.const (homVertexEquiv _ NFin.{u}
      (smashProj moduleOperad.proj (singleCubesProj.{u} d))) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (comp_const _ _))
    exact (congrArg (Subcomplex.homOfLE (inf_le_left : moduleBifunctors _ q ≤ _) ≫ ·)
      (fibre_ι_comp _ _)).trans (comp_const _ _)
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left
    (littleIntervalModules ▷ (singleCubes.{u} d : SSet.{u}))
    (FurtherTheory.SetCentres.areNaturallyEquivalentOver_of_isInvertibleEdge m _ hmq hk)
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left (lift (𝟙 _) (SSet.const B)) hE
  rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry,
    ← homVertexEquiv_symm_app_eq_lift_comp_uncurry] at h₂
  let F := (FurtherTheory.intervalModules ▷ (cubeFamilies.{u} d : SSet.{u})) ≫
    (homVertexEquiv _ V).symm (G.app _ s).1
  let Z := FurtherTheory.cubesProduct (Nat.add_comm 1 d) ≫
    (homVertexEquiv _ V).symm (HC.app _ B).1.1
  have h : AreNaturallyEquivalentOver q (((singleCubes.{u} 1).ι ⊗ₘ (singleCubes.{u} d).ι) ≫ F)
      (((singleCubes.{u} 1).ι ⊗ₘ (singleCubes.{u} d).ι) ≫ Z) := by
    refine CatTransfer.areNaturallyEquivalentOver_trans hq ?_ ?_ (G :=
      (littleIntervalModules ▷ (singleCubes.{u} d : SSet.{u})) ≫
        (homVertexEquiv _ V).symm (S.app _ B).1)
    · refine (congrArg (AreNaturallyEquivalentOver q · _) ?_).mp h₁
      have e : m.app _ (i.app _ (G.app _ s)) = ((MonoidalClosed.pre
          (moduleOperad.ι ⊗ₘ (singleCubes.{u} d).ι)).app V).app _ (G.app _ s).1 :=
        congrArg (fun f => f.app (op ⦋0⦌) (G.app _ s)) hi
      exact (congrArg (fun x => littleIntervalModules ▷ (singleCubes.{u} d : SSet.{u}) ≫
        (homVertexEquiv _ V).symm x) e).trans
          (congrArg (_ ≫ ·) (homVertexEquiv_symm_pre_app _ _))
    · refine (congrArg₂ (AreNaturallyEquivalentOver q) ?_ ?_).mp h₂
      · exact homVertexEquiv_symm_pre_app _ _
      · exact (homVertexEquiv_symm_pre_app _ _).trans (Category.assoc _ _ _)
  obtain ⟨σ₁, H₁, -, -, hσ₁, hH₁, hc₁, -⟩ :=
    FieldTheoryResults.DefectTriple.exists_singles_homotopy_restrict.{u} 1
  obtain ⟨σ, H, -, -, hσ, hH, hc, -⟩ :=
    FieldTheoryResults.DefectTriple.exists_singles_homotopy_restrict.{u} d
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  refine areNaturallyEquivalentOver_of_part hq (σ := σ₁ ⊗ₘ σ)
    (H := lift (fst _ _ ▷ Δ[1] ≫ H₁) (snd _ _ ▷ Δ[1] ≫ H)) ?_ ?_ (fun w => ?_) (fun w => ?_) ?_ h
  · rw [tensorHom_comp_tensorHom, comp_lift, ι₀_comp_assoc, ι₀_comp_assoc, hσ₁, hσ]
    rfl
  · rw [comp_lift, ι₁_comp_assoc, ι₁_comp_assoc, hH₁, hH, Category.comp_id, Category.comp_id]
    exact lift_fst_snd
  · exact (vertex_mem_fullSubcomplex_iff _).1 (G.app _ s).2.1.2 _ _
      (FurtherTheory.isCoCartesianEdge_intervalModules _ (hc₁ w.1)) (hc w.2)
  · exact ((vertex_mem_fullSubcomplex_iff _).1 (HC.app _ B).1.2.2).2 _
      (isCoCartesianEdge_app_of_each (isCoCartesianFibration_cubeFamilies.{u} (d + 1)).1 _ _ _
        (FurtherTheory.isCoCartesianEdge_cubesProduct_σ _ _ (hc₁ w.1) _)
        (FurtherTheory.isCoCartesianEdge_cubesProduct_σ_left _ _ _ (hc w.2)))
  · have hG := (homVertexEquiv_symm_map_app q (G.app _ s).1).symm.trans
      ((Equiv.symm_apply_eq _).2 ((vertex_mem_fibre_iff _ _ _).1 (G.app _ s).2.1.1))
    have hZ := ((vertex_mem_fullSubcomplex_iff _).1 (HC.app _ B).1.2.2).1
    rw [Category.assoc, Category.assoc, hZ, FurtherTheory.cubesProduct_comp_proj, hG,
      ← FurtherTheory.intervalModules_comp_moduleEnvelope]
    rfl

end ChainFactorization

end
