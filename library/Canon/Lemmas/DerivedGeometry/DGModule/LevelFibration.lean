import Canon.Lemmas.DerivedGeometry.AnimatedDG.KanAddCommGrp
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DGModule.Cells
import Canon.Lemmas.DerivedGeometry.DGModule.GroupFibration
import Canon.Lemmas.DerivedGeometry.DGModule.LevelMapping
import Canon.Lemmas.DerivedGeometry.DGModule.Recursion

/-!
# Restriction along an inclusion of cells is a Kan fibration

Over a `ℚ`-algebra the forms on a simplex that vanish on a horn form an acyclic complex.  Hence a
simplex of maps out of a subcomplex of cells with trivial faces on a horn extends to all the
cells with the same faces, and restriction of mapping spaces is a Kan fibration.

## Main definitions and results

* `DerivedGeometry.DGModule.precompMap g N`: precomposition on mapping spaces.
* `DerivedGeometry.DGModule.postcompMap M g`: postcomposition on mapping spaces.
* `DerivedGeometry.DGModule.exists_extend_horn_zero`: extension over cells.
* `DerivedGeometry.DGModule.fibration_precompMap_mapBasis`: the fibration.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject HomotopicalAlgebra
  SSet.modelCategoryQuillen

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {M M' N N' : SemifreeModule R.obj}

/-- Composition with a constant simplex commutes with pullback. -/
theorem levelHom_comp_pullbackMap (g : M.toDGModule ⟶ M'.toDGModule) {d e : SimplexCategoryᵒᵖ}
    (f : d ⟶ e) (F : LevelHom M' N d) :
    levelHom g e ≫ pullbackMap f F = pullbackMap f (levelHom g d ≫ F) := by
  rw [pullbackMap_comp, pullbackMap_levelHom]

/-- Composition with a constant simplex commutes with pullback. -/
theorem pullbackMap_comp_levelHom (g : N.toDGModule ⟶ N'.toDGModule) {d e : SimplexCategoryᵒᵖ}
    (f : d ⟶ e) (F : LevelHom M N d) :
    pullbackMap f F ≫ levelHom g e = pullbackMap f (F ≫ levelHom g d) := by
  rw [pullbackMap_comp, pullbackMap_levelHom]

/-- Precomposition with a map of modules, on mapping spaces. -/
noncomputable def precompMap (g : M.toDGModule ⟶ M'.toDGModule) (N : SemifreeModule R.obj) :
    mapSpace M' N ⟶ mapSpace M N where
  app d := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun F => levelHom g d ≫ F)
    fun _ _ => Preadditive.comp_add _ _ _ _ _ _)
  naturality d e f := by
    ext F : 2
    exact levelHom_comp_pullbackMap g f F

/-- Postcomposition with a map of modules, on mapping spaces. -/
noncomputable def postcompMap (M : SemifreeModule R.obj) (g : N.toDGModule ⟶ N'.toDGModule) :
    mapSpace M N ⟶ mapSpace M N' where
  app d := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun F => F ≫ levelHom g d)
    fun _ _ => Preadditive.add_comp _ _ _ _ _ _)
  naturality d e f := by
    ext F : 2
    exact pullbackMap_comp_levelHom g f F

/-- Restriction is zero on combinations of values it kills. -/
theorem restrictLevel_extend_eq_zero {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e)
    (v : (levelMod M d).basis → (levelMod N d).toDGModule.carrier)
    (x : (levelMod M d).basis →₀ (levelAlg R d).carrier)
    (hv : ∀ j ∈ x.support, restrictLevel f N (v j) = 0) :
    restrictLevel f N ((levelMod M d).extend _ v x) = 0 := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun j hj => by rw [N.baseChangeMap_smul, hv j hj, smul_zero]

variable (h : M.basis → M'.basis) (hdeg : ∀ i, M'.degree (h i) = M.degree i)
  (hδ : ∀ i, M'.differential (h i) = Finsupp.mapDomain h (M.differential i))

theorem levelHom_mapBasis_gen (d : SimplexCategoryᵒᵖ) (i : M.basis) :
    (levelHom (SemifreeModule.mapBasis h hdeg hδ) d).toLinearMap ((levelMod M d).gen i).val =
      ((levelMod M' d).gen (h i)).val := by
  refine (levelHom_gen _ i).trans ?_
  rw [SemifreeModule.mapBasis_gen]
  exact SemifreeModule.toBaseChange_gen _ _

variable [Algebra ℚ k] {n : ℕ} (v : Fin (n + 2))

include hdeg hδ in
/-- A simplex of maps out of a subcomplex of cells whose faces on a horn vanish extends to all
cells, with vanishing faces there. -/
theorem exists_extend_horn_zero (hinj : Function.Injective h) (f : LevelHom M N (op ⦋n + 1⦌))
    (hf : ∀ j, j ≠ v → pullbackMap (SimplexCategory.δ j).op f = 0) :
    ∃ F : LevelHom M' N (op ⦋n + 1⦌),
      (∀ j, j ≠ v → pullbackMap (SimplexCategory.δ j).op F = 0) ∧
        levelHom (SemifreeModule.mapBasis h hdeg hδ) _ ≫ F = f := by
  classical
  let D : SimplexCategoryᵒᵖ := op ⦋n + 1⦌
  let face (j : Fin (n + 2)) : D ⟶ op ⦋n⦌ := (SimplexCategory.δ j).op
  let Good (i : (levelMod M' D).basis) (w : (levelMod N D).toDGModule.carrier) : Prop :=
    (∀ j, j ≠ v → restrictLevel (face j) N w = 0) ∧
      ∀ i₀ : M.basis, h i₀ = i → w = f.toLinearMap ((levelMod M D).gen i₀).val
  have hf₀ : ∀ (i₀ : M.basis) j, j ≠ v →
      restrictLevel (face j) N (f.toLinearMap ((levelMod M D).gen i₀).val) = 0 := fun i₀ j hj =>
    (pullbackMap_gen (face j) f i₀).symm.trans
      (congrArg (fun g : LevelHom M N (op ⦋n⦌) =>
        g.toLinearMap ((levelMod M (op ⦋n⦌)).gen i₀).val) (hf j hj))
  obtain ⟨F, hF⟩ := (levelMod M' D).exists_hom_of_step (P := (levelMod N D).toDGModule) Good
    (by
      intro i w hw
      have hzero : ∀ j, j ≠ v → restrictLevel (face j) N
          ((levelMod M' D).extend _ w ((levelMod M' D).differential i)) = 0 := fun j hj =>
        restrictLevel_extend_eq_zero (face j) w _ fun l hl =>
          (hw l ((levelMod M' D).rank_lt i l (Finsupp.mem_support_iff.1 hl))).2.2.1 j hj
      by_cases hi : ∃ i₀, h i₀ = i
      · obtain ⟨i₀, rfl⟩ := hi
        refine ⟨f.toLinearMap ((levelMod M D).gen i₀).val, ?_, ?_, hf₀ i₀,
          fun i₁ e => by rw [hinj e]⟩
        · exact (hdeg i₀).symm ▸ f.map_mem ((levelMod M D).gen_mem i₀)
        · have hdiff : (levelMod M' D).differential (h i₀) =
              Finsupp.mapDomain h ((levelMod M D).differential i₀) := by
            show (M'.differential (h i₀)).mapRange ((constIncl R).app D).hom.toAlgHom
              (map_zero _) = _
            rw [hδ]
            exact (Finsupp.mapDomain_mapRange h (M.differential i₀) _ (map_zero _)
              fun a b => map_add _ a b).symm
          refine ((levelMod M D).d_apply_gen f i₀).trans ?_
          rw [hdiff]
          refine Eq.trans ?_ (Finsupp.linearCombination_mapDomain _ (v' := w) h _).symm
          simp only [Finsupp.linearCombination_apply]
          refine Finsupp.sum_congr fun l hl => congrArg (_ • ·) ?_
          refine ((hw (h l) ((levelMod M' D).rank_lt (h i₀) (h l) ?_)).2.2.2 l rfl).symm
          exact ne_of_eq_of_ne
            ((DFunLike.congr_fun hdiff (h l)).trans (Finsupp.mapDomain_apply hinj _ l))
            (Finsupp.mem_support_iff.1 hl)
      · obtain ⟨y, hy, hy₀, hdy⟩ := (levelMod N D).exists_kernel_primitive
          (fun j : {j // j ≠ v} => levelAlgMap R (face j.1))
          (fun m a ha ha₀ hda => by
            obtain ⟨c, hc, hc₀, hdc⟩ :=
              exists_horn_primitive R v ha (fun j hj => ha₀ ⟨j, hj⟩) hda
            exact ⟨c, hc, fun j => hc₀ j.1 j.2, hdc⟩)
          ((levelMod M' D).extend_differential_mem w i fun l hl => (hw l hl).1)
          (fun l j => congrArg (fun z : (levelMod N (op ⦋n⦌)).basis →₀
            (levelAlg R (op ⦋n⦌)).carrier => z l) (hzero j.1 j.2))
          ((levelMod M' D).d_extend_differential w i fun l hl => (hw l hl).2.1)
        exact ⟨y, hy, hdy, fun j hj => Finsupp.ext fun l => hy₀ l ⟨j, hj⟩,
          fun i₀ e => absurd ⟨i₀, e⟩ hi⟩)
  refine ⟨F, fun j hj => ?_, ?_⟩
  · refine (levelMod M' (op ⦋n⦌)).hom_ext fun i => ?_
    exact (pullbackMap_gen (face j) F i).trans ((hF i).1 j hj)
  · refine (levelMod M D).hom_ext fun i => ?_
    exact (congrArg F.toLinearMap (levelHom_mapBasis_gen h hdeg hδ D i)).trans
      ((hF (h i)).2 i rfl)

/-- Restriction of mapping spaces along an inclusion of cells is a Kan fibration. -/
theorem fibration_precompMap_mapBasis (hinj : Function.Injective h) :
    Fibration (Functor.whiskerRight (precompMap (SemifreeModule.mapBasis h hdeg hδ) N)
      (forget AddCommGrpCat.{u}) :
        (mapSpace M' N ⋙ forget AddCommGrpCat.{u} : SSet.{u}) ⟶
          mapSpace M N ⋙ forget AddCommGrpCat.{u}) :=
  fibration_addCommGrp _ fun _ v f hf => exists_extend_horn_zero h hdeg hδ v hinj f hf

omit [Algebra ℚ k] in
/-- The mapping spaces are Kan complexes. -/
theorem kanComplex_mapSpace :
    SSet.KanComplex (mapSpace M N ⋙ forget AddCommGrpCat.{u} : SSet.{u}) :=
  kanComplex_simplicialAddCommGrp _

end DerivedGeometry.DGModule
