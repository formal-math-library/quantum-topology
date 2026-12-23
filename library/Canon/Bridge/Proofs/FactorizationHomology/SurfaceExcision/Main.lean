import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.CollarExcision
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ContainsEndsColimit
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ContractibleEquivalence
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.DiscDescentProof
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.RelativeTensor
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.LocallyConstant
import Canon.FactorizationHomology.SurfaceExcision.Statements

/-!
# Assembly of excision for factorization homology of surfaces

The three properties of a functor on surfaces are collected in `HasExcisionProperties`.  A
factorization homology functor has them as soon as its algebras of products do not depend on the
coordinates.

## Main definitions and results

* `FactorizationHomology.Bridge.HasExcisionProperties`
* `FactorizationHomology.Bridge.hasExcisionProperties_of_independence`
* `FactorizationHomology.Bridge.surfaceExcision_of_pieces`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

variable (s : Bool) {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q]
  (A : (Disk2Op.{u} s false : SSet.{u + 1}) ⟶ V) (G : (Mfld2Op.{u} s).1 ⟶ V)

/-- The functor is the algebra on the disks and inverts the embeddings of the plane in contractible
surfaces. -/
def HasDiskValues : Prop :=
  AreNaturallyEquivalentOver q ((Disk2Op.{u} s false).ι ≫ G) A ∧
    ∀ U : Surface.{u} s, ContractibleSpace U →
      (∃ e : SSet.Edge (Mfld2Op.pt (Surface.plane s)) (Mfld2Op.pt U),
        yonedaEquiv.symm e.edge ≫ (Mfld2Op s).2 =
          SSet.const (Mfld2Op.pt U) ≫ (Mfld2Op s).2) ∧
      ∀ e : SSet.Edge (Mfld2Op.pt (Surface.plane s)) (Mfld2Op.pt U),
        yonedaEquiv.symm e.edge ≫ (Mfld2Op s).2 =
            SSet.const (Mfld2Op.pt U) ≫ (Mfld2Op s).2 →
          AreNaturallyEquivalentOver q (yonedaEquiv.symm e.edge ≫ G)
            (SSet.const (Mfld2Op.pt U) ≫ G)

/-- The values on the slices of a product are an algebra that does not depend on the coordinates. -/
def HasProductAlgebras : Prop :=
  ∀ (M : Surface.{u} s) (Y : Type u) [TopologicalSpace Y],
    IsManifoldWithCorners 1 Y → ∀ h : M ≃ₜ Y × ℝ,
      IsE1Algebra q
          ((Mfld2Op.preimage M Set.univ (ContinuousMap.snd.comp (h : C(M, Y × ℝ)))
            (fun _ => Set.mem_univ _)).1.1 ≫ G) ∧
        ∀ h' : M ≃ₜ Y × ℝ,
          (s = false ∨ ∀ x₀ : M, ContractibleSpace (connectedComponent x₀) ∨
              ∃ t : ℝ, ∀ x ∈ connectedComponent x₀, (h' x).2 ≤ 0 → (h x).2 ≤ t) →
          AreNaturallyEquivalentOver q
            ((Mfld2Op.preimage M Set.univ (ContinuousMap.snd.comp (h : C(M, Y × ℝ)))
              (fun _ => Set.mem_univ _)).1.1 ≫ G)
            ((Mfld2Op.preimage M Set.univ (ContinuousMap.snd.comp (h' : C(M, Y × ℝ)))
              (fun _ => Set.mem_univ _)).1.1 ≫ G)

/-- The functor takes collar-gluings to relative tensor products. -/
def HasCollarExcision : Prop :=
  ∀ (M : Surface.{u} s) (f : C(M, ℝ)) (hf : M.IsCollarGluing f) (Y : Type u)
    [TopologicalSpace Y] (g : M.collar hf ≃ₜ Y × ℝ), M.IsCollarTrivialization f g →
    IsModulePair q
      ((Mfld2Op.preimage (M.collar hf) Set.univ
        (ContinuousMap.snd.comp (g : C(M.collar hf, Y × ℝ)))
        (fun _ => Set.mem_univ _)).1.1 ≫ G)
      ((Mfld2Op.preimage M (Set.Icc (-1) 1) f hf.1).1.1 ≫ G) ∧
    IsRelativeTensorProduct q
      ((Mfld2Op.preimage (M.collar hf) Set.univ
        (ContinuousMap.snd.comp (g : C(M.collar hf, Y × ℝ)))
        (fun _ => Set.mem_univ _)).1.1 ≫ G)
      ((Mfld2Op.preimage M (Set.Icc (-1) 1) f hf.1).1.1 ≫ G)
      ((Mfld2Op.preimage M (Set.Icc (-1) 1) f hf.1).2.1 ≫ G)

/-- The three properties of the excision theorem. -/
def HasExcisionProperties : Prop :=
  HasDiskValues s q A G ∧ HasProductAlgebras s q G ∧ HasCollarExcision s q G

variable {s q A G}

/-- A factorization homology functor has the three properties when its algebras of products do
not depend on the coordinates. -/
theorem hasExcisionProperties_of_independence
    (hG : IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A G)
    (hindep : ∀ (M : Surface.{u} s) (Y : Type u) [TopologicalSpace Y],
      IsManifoldWithCorners 1 Y → ∀ h h' : M ≃ₜ Y × ℝ,
        (s = false ∨ ∀ x₀ : M, ContractibleSpace (connectedComponent x₀) ∨
            ∃ t : ℝ, ∀ x ∈ connectedComponent x₀, (h' x).2 ≤ 0 → (h x).2 ≤ t) →
        AreNaturallyEquivalentOver q
          ((Mfld2Op.preimage M Set.univ (ContinuousMap.snd.comp (h : C(M, Y × ℝ)))
            (fun _ => Set.mem_univ _)).1.1 ≫ G)
          ((Mfld2Op.preimage M Set.univ (ContinuousMap.snd.comp (h' : C(M, Y × ℝ)))
            (fun _ => Set.mem_univ _)).1.1 ≫ G)) :
    HasExcisionProperties s q A G := by
  have := (inferInstance : IsSymmetricMonoidal q).isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  have hdesc := hasDiscDescent_of_isLeftKanExtendedFromDisk2 hG.1.1 hG.2.1
  have hplane : ∀ U : Surface.{u} s, ContractibleSpace U → ∀ g : Surface.plane.{u} s ⟶ U,
      IsInvertibleEdge (Edge.mk' (G.app _
        (OperadicNerve.edge (Mfld2Op.singleHom g)))) := fun U _ g =>
    Mfld2Op.isInvertibleEdge_map_edge_of_contractible q G hG.1.1 hG.2.1 g
  refine ⟨⟨hG.2.2, fun U hU => ⟨Surface.exists_edge_plane U, fun e he =>
    Mfld2Op.areNaturallyEquivalentOver_const_of_contractible q G hG.1.1 hG.2.1 e he⟩⟩,
    fun M Y _ hY h => ?_, fun M f hf Y _ g hg => ?_⟩
  · exact ⟨isE1Algebra_preimage_product hG.1 hplane hY (hdesc M) h,
      fun h' => hindep M Y hY h h'⟩
  have hT := isAlgebra_preimage_collarGluing hG.1 hplane (hdesc M) hf hg
  have hpair := isModulePair_preimage hG.1 M f hf Y g hg
    (isE1Algebra_preimage_collar hG.1 hplane hf hg (hdesc (M.collar hf))) hT
  refine ⟨hpair, isRelativeTensorProduct_preimage hG.1 M f hf.1 _ hpair fun h x hh hx =>
    exists_bar_of_isColimitCocone hT ?_ hx
      (isColimitCocone_containsEnds hG.1.1 M (hdesc M) f hf.1 hh hx)⟩
  rw [hh]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ G)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Mfld2Op.ofNerve s)
      (InfinityCat.ι₀_nerveCocone (Mfld2Op.preimage.cocone M f hf.1)))))

/-- The excision theorem from existence, the three properties and uniqueness. -/
theorem surfaceExcision_of_pieces
    (hex : ∃ F : (Mfld2Op.{u} s).1 ⟶ V,
      IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A F)
    (hprops : ∀ F : (Mfld2Op.{u} s).1 ⟶ V,
      IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A F →
        HasExcisionProperties s q A F)
    (huniq : ∀ F : (Mfld2Op.{u} s).1 ⟶ V,
      IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A F →
        ∀ G : (Mfld2Op.{u} s).1 ⟶ V, IsSymMonFunctor (Mfld2Op s).2 q G →
          HasExcisionProperties s q A G →
            AreNaturallyEquivalentOver q ((Mfld2Op.finitary.{u} s).ι ≫ G)
              ((Mfld2Op.finitary.{u} s).ι ≫ F)) :
    (∃ F : (Mfld2Op.{u} s).1 ⟶ V,
        IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A F) ∧
      ∀ F : (Mfld2Op.{u} s).1 ⟶ V,
        IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A F →
        HasExcisionProperties s q A F ∧
          ∀ G : (Mfld2Op.{u} s).1 ⟶ V, IsSymMonFunctor (Mfld2Op s).2 q G →
            HasExcisionProperties s q A G →
            AreNaturallyEquivalentOver q ((Mfld2Op.finitary.{u} s).ι ≫ G)
              ((Mfld2Op.finitary.{u} s).ι ≫ F) :=
  ⟨hex, fun F hF => ⟨hprops F hF, huniq F hF⟩⟩

end FactorizationHomology.Bridge

end
