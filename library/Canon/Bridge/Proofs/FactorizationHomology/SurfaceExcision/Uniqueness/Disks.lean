/-
Functors with the properties of excision that agree on the disks agree on the finitary surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ContractibleEquivalence
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.Setup
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.CollarColimit
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.DecompositionClosed
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.Finitary

/-!
# Uniqueness from a transformation that is invertible on the disks

A transformation from a left Kan extension from disks to a symmetric monoidal functor on surfaces
that inverts the embeddings of the plane in contractible surfaces and has relative tensor products
at collar-gluings makes the two equivalent on the finitary surfaces, if it is invertible on the
disks and the extension has colimit cocones at collar-gluings.

## Main results

* `FactorizationHomology.Mfld2Op.isDisksVertex_pt_plane`
* `FactorizationHomology.Bridge.areNaturallyEquivalentOver_finitary_of_disks`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace FactorizationHomology

/-- The plane is a family of disks. -/
theorem Mfld2Op.isDisksVertex_pt_plane (s : Bool) :
    Mfld2Op.IsDisksVertex s (Mfld2Op.pt (Surface.plane.{u} s)) := by
  have : ∀ S : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s),
      S = ⟨1, fun _ => Surface.plane s⟩ → ∀ i, Surface.IsDiskUnion false (S.2 i) := by
    rintro _ rfl _
    exact Surface.IsDiskUnion.of_mem_models (by decide)
  exact this _ (OperadicNerve.family_vertex _)

namespace Bridge

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [hq : IsSymmetricMonoidal q]
  {F G : (Mfld2Op.{u} s).1 ⟶ V}

/-- A transformation from a left Kan extension from disks to a symmetric monoidal functor with
the properties of excision, invertible on the disks, makes the two equivalent on the finitary
surfaces. -/
theorem areNaturallyEquivalentOver_finitary_of_disks
    (hF : IsSymMonFunctor (Mfld2Op.{u} s).2 q F)
    (hFk : IsLeftKanExtendedFromDisk2.{u, u} s false q F)
    (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G)
    (hGU : ∀ U : Surface.{u} s, ContractibleSpace U →
      ∀ e : SSet.Edge (Mfld2Op.pt (Surface.plane.{u} s)) (Mfld2Op.pt U),
        yonedaEquiv.symm e.edge ≫ (Mfld2Op.{u} s).2 =
            SSet.const (Mfld2Op.pt U) ≫ (Mfld2Op.{u} s).2 →
          AreNaturallyEquivalentOver q (yonedaEquiv.symm e.edge ≫ G)
            (SSet.const (Mfld2Op.pt U) ≫ G))
    (hGT : ∀ (M : Surface.{u} s) (f : C(M, ℝ)) (hf : M.IsCollarGluing f) (Y : Type u)
      [TopologicalSpace Y] (g : M.collar hf ≃ₜ Y × ℝ), M.IsCollarTrivialization f g →
      IsRelativeTensorProduct q
        ((Mfld2Op.preimage (M.collar hf) Set.univ
          (ContinuousMap.snd.comp (g : C(M.collar hf, Y × ℝ)))
          (fun _ => Set.mem_univ _)).1.1 ≫ G)
        ((Mfld2Op.preimage M (Set.Icc (-1) 1) f hf.1).1.1 ≫ G)
        ((Mfld2Op.preimage M (Set.Icc (-1) 1) f hf.1).2.1 ≫ G))
    (hFcol : ∀ (M : Surface.{u} s) (f : C(M, ℝ)) (hf : M.IsCollarGluing f)
      (k : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶
        (underlying q : SSet.{u + 1})) (x : (underlying q : SSet.{u + 1}) _⦋0⦌),
      k ≫ (underlying q).ι = (Mfld2Op.preimage M (Set.Icc (-1) 1) f hf.1).2.1 ≫ F →
      ι₁ ≫ k = SSet.const x →
      IsColimitCocone (nerveMap IntervalOp.Disc.containsEnds.ι ▷ Δ[1] ≫ k) x)
    {h : (Mfld2Op.{u} s).1 ⊗ Δ[1] ⟶ V} (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G)
    (hb : h ≫ q = fst _ _ ≫ (Mfld2Op.{u} s).2)
    (hdisk : ∀ x, Mfld2Op.IsDisksVertex s x → IsEquivalenceEdge_o (Edge.mk' (track h x))) :
    AreNaturallyEquivalentOver q ((Mfld2Op.finitary.{u} s).ι ≫ G)
      ((Mfld2Op.finitary.{u} s).ι ≫ F) := by
  have : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine areNaturallyEquivalentOver_finitary_of_isDecompositionClosed hF hG h h₀ h₁ hb
    (isDecompositionClosed_track hF hG h₀ h₁ hb (fun U hU => ?_)
      (hdisk _ (Mfld2Op.isDisksVertex_pt_plane s))
      fun M f hf Y _ g hg T hT k x hk hx => ?_)
  · obtain ⟨e, he⟩ := Surface.exists_edge_plane U
    exact ⟨e, Mfld2Op.areNaturallyEquivalentOver_const_of_contractible q F hF.1 hFk e he,
      hGU U hU e he⟩
  rcases hT with rfl | rfl
  · exact hFcol M f hf k x hk hx
  · exact isColimitCocone_containsEnds_of_lift (hGT M f hf Y g hg) hk hx

end Bridge

end FactorizationHomology
