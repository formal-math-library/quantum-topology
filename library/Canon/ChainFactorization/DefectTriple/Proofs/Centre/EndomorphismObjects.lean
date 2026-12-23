/-
A centre of an algebra over the little cubes is the centralizer of the identity of the algebra.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.CentreOnSlices
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.LittleCubesModules
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PointedModules

/-!
# Centres over the little cubes are centralizers of identities

The centre of an algebra `B` over the little cubes in a tensor-presentable category, on one
object `X` of them, is final among the objects under the unit that act on `B` as a module over
itself at `X`.  So it is the centralizer of the identity of that module (Lurie, *Higher algebra*,
5.3.1.30).

## Main results

* `FieldTheoryResults.DefectTriple.isModuleCentralizer_of_isCentre`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

open SliceActions

/-- **Centralizers of identities from final pointed actions.** -/
theorem isModuleCentralizer_of_actionsOn {d : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    (hq : IsSymmetricMonoidal q) (B : (cubeFamilies.{1} d : SSet.{1}) ⟶ V)
    (hB : IsOperadMap (singleCubesProj.{1} d) q ((singleCubes.{1} d).ι ≫ B))
    (X : (singleCubes.{1} d : SSet.{1}) _⦋0⦌)
    (z : (actionsOn q B (altSlice.forget (SSet.const X)) : SSet.{1}) _⦋0⦌)
    (hz : IsHomTerminal _ z) :
    IsModuleCentralizer (singleCubesProj.{1} d) q ((singleCubes.{1} d).ι ≫ B) X
      (lift pointedToSmall (SSet.const (identityArrow X)) ≫ (homVertexEquiv _ V).symm z.1) := by
  let L := altSlice (SSet.const X : (Δ[0] : SSet.{1}) ⟶ (singleCubes.{1} d : SSet.{1}))
  let k : (pointedModules.{1} : SSet.{1}) ⊗ L ≅ nerve SmallFamily.{1} ⊗ L :=
    whiskerRightIso pointedIsoSmall L
  have hv : k.hom ≫ nerve SmallFamily.{1} ◁ altSlice.forget (SSet.const X) ≫
      nerve SmallFamily.{1} ◁ (singleCubes.{1} d).ι ≫
        smashProj smallEnvelope (cubeFamilies.proj.{1} d) =
      smashProj (pointedModules.ι ≫ moduleOperad.proj)
        (altSlice.forget _ ≫ singleCubesProj.{1} d) := rfl
  have hm : lift (SSet.const pointedModules.module) (𝟙 L) ≫ k.hom =
      lift (SSet.const (nerveEquiv.symm smallModule.{1})) (𝟙 L) :=
    (lift_whiskerRight _ _ _).trans (congrArg (lift · (𝟙 L)) ((const_comp _ _).trans
      (congrArg SSet.const (ComposableArrows.ext₀ rfl))))
  let P' : ((pointedModules.{1} : SSet.{1}) ⊗ L ⟶ V) → Prop := fun g =>
    (∀ e l, IsInertEdgeOver moduleOperad.proj e.1 →
        IsInertEdgeOver (singleCubesProj.{1} d) ((altSlice.forget _).app _ l) →
          IsInertEdgeOver q (g.app _ (e, l))) ∧
      ∀ w : (pointedModules.{1} : SSet.{1}) _⦋0⦌, (nerveEquiv w.1.1).points.2 = ∅ → ∀ l,
        IsCoCartesianEdge q (g.app _ ((pointedModules : SSet.{1}).σ 0 w, l))
  have hP : ∀ g : nerve SmallFamily.{1} ⊗ L ⟶ V,
      g ≫ q = nerve SmallFamily.{1} ◁ altSlice.forget (SSet.const X) ≫
        nerve SmallFamily.{1} ◁ (singleCubes.{1} d).ι ≫
          smashProj smallEnvelope (cubeFamilies.proj.{1} d) →
      (IsPointedAction q (inertOver (cubeFamilies.proj.{1} d)
        (altSlice.forget (SSet.const X) ≫ (singleCubes.{1} d).ι)) Set.univ g ↔
          P' (k.hom ≫ g)) := fun g hg => by
    refine and_congr ⟨fun h e l he hl => ?_, fun h e l hl he => ?_⟩
      ⟨fun h w hw l => ?_, fun h x hx l _ => ?_⟩
    · have hkg : (k.hom ≫ g) ≫ q = smashProj (pointedModules.ι ≫ moduleOperad.proj)
          (altSlice.forget _ ≫ singleCubesProj.{1} d) := by rw [Category.assoc, hg, hv]
      refine ⟨(congrArg (fun f => NFin.IsInertEdge (f.app (op ⦋1⦌) (e, l))) hkg).mpr
        (isInertEdge_smashProj _ _ he.1 hl.1), ?_⟩
      exact h (pointedToSmall.app _ e) l ((isInertEdgeOver_singleCubes_iff _).1 hl)
        ((isInertEdgeOver_moduleOperad_iff e.1).1 he)
    · exact (h (smallToPointed.app _ e) l ((isInertEdgeOver_moduleOperad_iff _).2 he)
        ((isInertEdgeOver_singleCubes_iff _).2 hl)).2
    · exact (congrArg (fun v => IsCoCartesianEdge q (g.app _ ((nerve SmallFamily.{1}).σ 0 v, l)))
        (nerveEquiv.symm_apply_apply _)).mp (h (nerveEquiv (pointedToSmall.app _ w))
          (fun i hi => (hw ▸ hi : i ∈ (∅ : Set _))) l trivial)
    · exact h (smallToPointed.app _ (nerveEquiv.symm x)) (Set.eq_empty_of_forall_notMem hx) l
  obtain ⟨z', hz', hz't⟩ := exists_isHomTerminal_restrict (P' := P') k hv hm hP z hz
  refine ⟨hq, hB, z', ?_, hz't⟩
  rw [hz']
  rfl

open Squares

/-- The identity of an object as an arrow out of it. -/
theorem cellArrows_identity {D : SSet.{u}} (X : D _⦋0⦌)
    (c : (cells (𝟙 D) (SSet.const X)) _⦋0⦌) (hc : c.1 = (SSet.const X, SSet.const X)) :
    (cellArrows (𝟙 D) (SSet.const X)).app _ c = (arrowsFrom.idArrow (𝟙 D)).app _ X := by
  have hX : SSet.yonedaEquiv ((SSet.const X : (Δ[0] : SSet.{u}) ⟶ D) ≫ arrowsFrom.idArrow (𝟙 D)) =
      (arrowsFrom.idArrow (𝟙 D)).app _ X := by
    rw [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
  refine Eq.trans (b := SSet.yonedaEquiv (cellSquare (SSet.const X : (Δ[0] : SSet.{u}) ⟶ D)
    (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) c).arrow) rfl
      ((congrArg SSet.yonedaEquiv (arrowsFrom.hom_ext ?_ ?_)).trans hX)
  · rw [Square.arrow, arrowsFrom.mk_base, Category.assoc, arrowsFrom.idArrow_base, Category.comp_id]
    exact SSet.comp_const _ _
  · rw [Square.arrow, arrowsFrom.homotopy_mk, arrowsFrom.homotopy_comp, arrowsFrom.homotopy_idArrow]
    change _ ≫ _ ≫ c.1.1 = _
    rw [hc, SSet.comp_const, SSet.comp_const, whiskerRight_fst_assoc, Category.comp_id,
      SSet.comp_const]

variable {d : ℕ}

/-- **A centre is the centralizer of an identity.** -/
theorem isModuleCentralizer_of_isCentre {κ : Cardinal.{0}}
    {C : SymmetricMonoidalInfinityCategory.{1}} (hC : C.IsTensorPresentable κ)
    (B : (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) _⦋0⦌)
    {F : (algebraActions (cubeFamilies.proj.{1} d) C.proj B : SSet.{1}) _⦋0⦌}
    (hF : IsCentre (cubeFamilies.proj.{1} d) C.proj B F) (X : (singleCubes.{1} d : SSet.{1}) _⦋0⦌) :
    IsModuleCentralizer (singleCubesProj.{1} d) C.proj
      ((singleCubes.{1} d).ι ≫ (homVertexEquiv _ _).symm B.1) X
      (pointedModules.ι ≫ lift moduleOperad.ι (SSet.const ((singleCubes.{1} d).ι.app _ X)) ≫
        (homVertexEquiv _ _).symm F.1) := by
  obtain ⟨y, hy, hs⟩ := exists_arrowActions_of_isCentre hC B hF
  obtain ⟨z, hz, hzt⟩ := hs (SSet.const X)
  have key := isModuleCentralizer_of_actionsOn C.isSymmetricMonoidal ((homVertexEquiv _ _).symm B.1)
    (isOperadMap_singleCubes B) X z hzt
  refine (congrArg (IsModuleCentralizer _ _ _ _)
    ((congrArg (lift pointedToSmall (SSet.const (identityArrow X)) ≫ ·) hz).trans ?_)).mp key
  have e : lift pointedToSmall (SSet.const (identityArrow X)) ≫
      nerve SmallFamily.{1} ◁ cellArrows (𝟙 _) (SSet.const X) =
        lift pointedToSmall (SSet.const X) ≫ nerve SmallFamily.{1} ◁ arrowsFrom.idArrow (𝟙 _) := by
    refine (lift_whiskerLeft _ _ _).trans (Eq.trans (congrArg (lift pointedToSmall) ?_)
      (lift_whiskerLeft _ _ _).symm)
    exact (const_comp _ _).trans ((congrArg SSet.const
      (cellArrows_identity X (identityArrow X) rfl)).trans (const_comp _ _).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (homVertexEquiv _ _).symm y.1) e).trans
    ((Category.assoc _ _ _).trans (congrArg (lift pointedToSmall (SSet.const X) ≫ ·) hy)))

end FieldTheoryResults.DefectTriple

end
