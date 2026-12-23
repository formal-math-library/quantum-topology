/-
Proof of excision for factorization homology of surfaces.
-/
import Canon.FactorizationHomology.SurfaceExcision.Statements
import Canon.Bridge.Proofs.FactorizationHomology.Finality.DiskSifted
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.Functor
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.Monoidal
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Main
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ProductIndependence.Coordinates
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.Excision

/-!
# Excision for factorization homology of surfaces: proof

## Main result

* `FactorizationHomology.surface_factorizationHomology_excision_proved`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat InfinityCat.Rectification

namespace FactorizationHomology

open Bridge

-- Keep the instance path of the statement: the imports of the proof bring in a second one.
attribute [local instance 2000] CategoryTheory.CategoryStruct.toQuiver in
/-- **Excision for factorization homology of surfaces.**

Route: the source quotes the theorem from Ayala and Francis (2015) and Ayala, Francis and Tanaka
(2017).  Existence, by left Kan extension from the disks (Lurie, Higher algebra), is
`FactorizationHomology.Mfld2Op.exists_extension_of_isDiskAlgebra`; that the disks in a surface form
a sifted category is `FactorizationHomology.Mfld2Op.isSifted_memberSlice`.  A functor so extended
has descent along discs by
`FactorizationHomology.Bridge.hasDiscDescent_of_isLeftKanExtendedFromDisk2`, and from this excision
and the algebras of products by
`FactorizationHomology.Bridge.hasExcisionProperties_of_independence`; the algebras do not depend
on the coordinates by
`FactorizationHomology.Bridge.areNaturallyEquivalentOver_preimage_coordinates`.  The
characterisation by the three properties, as in the papers an induction along decompositions into
collar-gluings, here of finitary surfaces, is
`FactorizationHomology.Bridge.areNaturallyEquivalentOver_finitary_of_extension`.  Departures: the
disks have no corners, and excision is deduced from descent along discs and the localisation of
discs at isotopies and not from a push-forward to the interval. -/
theorem surface_factorizationHomology_excision_proved (s : Bool)
    {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) [hq : IsSymmetricMonoidal q]
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    (A : (Disk2Op.{u} s false : SSet.{u + 1}) ⟶ V) (hA : IsDiskAlgebra s false q A) :
    let P : ((Mfld2Op.{u} s).1 ⟶ V) → Prop := fun G =>
      (AreNaturallyEquivalentOver q ((Disk2Op.{u} s false).ι ≫ G) A ∧
          ∀ U : Surface.{u} s, ContractibleSpace U →
            (∃ e : SSet.Edge (Mfld2Op.pt (Surface.plane s)) (Mfld2Op.pt U),
              yonedaEquiv.symm e.edge ≫ (Mfld2Op s).2 =
                SSet.const (Mfld2Op.pt U) ≫ (Mfld2Op s).2) ∧
            ∀ e : SSet.Edge (Mfld2Op.pt (Surface.plane s)) (Mfld2Op.pt U),
              yonedaEquiv.symm e.edge ≫ (Mfld2Op s).2 =
                  SSet.const (Mfld2Op.pt U) ≫ (Mfld2Op s).2 →
                AreNaturallyEquivalentOver q (yonedaEquiv.symm e.edge ≫ G)
                  (SSet.const (Mfld2Op.pt U) ≫ G)) ∧
        (∀ (M : Surface.{u} s) (Y : Type u) [TopologicalSpace Y],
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
                    (fun _ => Set.mem_univ _)).1.1 ≫ G)) ∧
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
    (∃ F : (Mfld2Op.{u} s).1 ⟶ V,
        IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A F) ∧
      ∀ F : (Mfld2Op.{u} s).1 ⟶ V,
        IsSurfaceFactorizationHomologyFunctor.{u, u} s false q A F →
        P F ∧ ∀ G : (Mfld2Op.{u} s).1 ⟶ V, IsSymMonFunctor (Mfld2Op s).2 q G → P G →
          AreNaturallyEquivalentOver q ((Mfld2Op.finitary.{u} s).ι ≫ G)
            ((Mfld2Op.finitary.{u} s).ι ≫ F) := by
  intro P
  obtain ⟨l, hl, Φ, g, hΦ, hΦc, hgq, hg, hgA⟩ :=
    Mfld2Op.exists_extension_of_isDiskAlgebra hq hV Mfld2Op.isSifted_memberSlice A hA
  have hmon : IsSymMonFunctor (Mfld2Op.{u} s).2 q (g ≫ elementsToTotal q) :=
    Mfld2Op.isSymMonFunctor_of_extension hq hA hΦc hgq hg hgA
  exact surfaceExcision_of_pieces
    ⟨g ≫ elementsToTotal q, hmon, isLeftKanExtendedFromDisk2_of_extension Φ hΦc hg, hgA⟩
    (fun F hF => hasExcisionProperties_of_independence hF
      (areNaturallyEquivalentOver_preimage_coordinates hF))
    (fun F hF G hG hGp =>
      areNaturallyEquivalentOver_finitary_of_extension hl Φ hΦ hΦc hg hmon hgA hF hG hGp)

end FactorizationHomology
