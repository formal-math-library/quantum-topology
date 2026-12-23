/-
Left Kan extension from disks in dimension zero.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.FactorizationHomology.KanExtension
import Canon.FactorizationHomology.Models.MappingSpaces
import Canon.Lemmas.FactorizationHomology.DimensionZero
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Existence

/-!
# Functors on zero-dimensional manifolds are left Kan extensions of their values on disks

In dimension `0` every finitary manifold is a disk, so the disks over `M` form the whole fat
slice over `M`, in which the identity of `M` is terminal.  Hence the cocone that a functor makes
on them is a colimit cocone.

## Main results

* `HomologyTheories.isColimitCylinder_cocone_comp`: the cocone that a map of quasicategories
  makes on the fat slice over a vertex is a colimit cocone, with vertex the value at the vertex.
* `HomologyTheories.leftKanExtendedFromDisks_zero`: in dimension `0` every functor over `N(Fin_*)`
  is a left Kan extension of its restriction to disks.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat FactorizationHomology
open Canon.RelativeExtension (isColimitCylinder_precomp_of_isIso)

noncomputable section

namespace HomologyTheories

variable {W Y : SSet.{u}} [Quasicategory W] [Quasicategory Y]

omit [Quasicategory W] in
/-- The collapsing cylinder on the slice over a vertex, followed by a map, is a colimit cocone
with vertex the value of the map at the vertex: the identity of the vertex is terminal. -/
theorem isColimitCylinder_slimCocone_comp (x : W _⦋0⦌) (U : W ⟶ Y) :
    IsColimitCylinder (altSliceOver.slimCocone x ≫ U) (U.app _ x) := by
  let S : (overVertex x).Subcomplex := overVertex.fullSlice x fun _ => True
  have hS : S = ⊤ := top_unique fun _ _ _ _ => trivial
  have : IsIso S.ι := by rw [hS]; exact (Subcomplex.topIso _).isIso_hom
  have h₁ : ι₁ ≫ S.ι ▷ Δ[1] ≫ altSliceOver.slimCocone x ≫ U = SSet.const (U.app _ x) := by
    rw [ι₁_comp_assoc, reassoc_of% altSliceOver.ι₁_slimCocone, const_comp, comp_const]
  have h : IsColimitCylinder (S.ι ▷ Δ[1] ≫ altSliceOver.slimCocone x ≫ U) (U.app _ x) := by
    refine overVertex.isColimitCylinder_fullSlice (Q := fun _ => True) trivial h₁ ?_
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ (isEquivalenceEdge_σ (U.app _ x))
    show Y.σ 0 (U.app _ x) = U.app _ (W.map _ (W.map _ (W.map _ (W.map _ x))))
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
    refine (σ_naturality_apply U 0 x).symm.trans (congrArg (U.app _) ?_)
    exact congrArg (fun θ => W.map θ x)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  have h' := isColimitCylinder_precomp_of_isIso (inv S.ι) h
  rwa [← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp] at h'

/-- The tautological cocone on the fat slice over a vertex, followed by a map, is a colimit
cocone with vertex the value of the map at the vertex. -/
theorem isColimitCylinder_cocone_comp (x : W _⦋0⦌) (U : W ⟶ Y) :
    IsColimitCylinder (altSliceOver.cocone x ≫ U) (U.app _ x) := by
  let T : (altSliceOver (yonedaEquiv.symm x)).Subcomplex :=
    (⊤ : W.Subcomplex).preimage (altSliceOver.forget _)
  let S : (overVertex x).Subcomplex := (⊤ : W.Subcomplex).preimage (overVertex.forget x)
  have : IsIso T.ι := (Subcomplex.topIso _).isIso_hom
  have : IsIso S.ι := (Subcomplex.topIso _).isIso_hom
  have : Quasicategory ((⊤ : W.Subcomplex) : SSet.{u}) :=
    quasicategory_of_iso (Subcomplex.topIso W).symm
  let k : (T : SSet.{u}) ⊗ Δ[1] ⟶ Y := T.ι ▷ Δ[1] ≫ altSliceOver.cocone x ≫ U
  have hk : ι₁ ≫ k = SSet.const (U.app _ x) := by
    rw [ι₁_comp_assoc, reassoc_of% altSliceOver.ι₁_cocone, const_comp, comp_const]
  have hf : ι₀ ≫ k = (⊤ : W.Subcomplex).fromPreimage (altSliceOver.forget _) ≫
      (⊤ : W.Subcomplex).ι ≫ U := by
    rw [ι₀_comp_assoc, reassoc_of% altSliceOver.ι₀_cocone, reassoc_of% Subcomplex.fromPreimage_ι]
  have hs : altSliceOver.ofSlimOn x ⊤ ▷ Δ[1] ≫ k =
      S.ι ▷ Δ[1] ≫ altSliceOver.slimCocone x ≫ U := by
    rw [← comp_whiskerRight_assoc, altSliceOver.ofSlimOn, altSliceOver.mapOn_ι,
      comp_whiskerRight_assoc, reassoc_of% altSliceOver.ofSlim_cocone]
  have h : IsColimitCylinder k (U.app _ x) :=
    (altSliceOver.isColimitCylinder_preimage_iff x ⊤ hk _ hf).1
      (hs ▸ isColimitCylinder_precomp_of_isIso S.ι (isColimitCylinder_slimCocone_comp x U))
  have h' := isColimitCylinder_precomp_of_isIso (inv T.ι) h
  rwa [← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp] at h'

section Zero

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]

/-- In dimension `0` every functor over the nerve of pointed finite sets is a left Kan extension
of its restriction to disks. -/
theorem leftKanExtendedFromDisks_zero {F : MfldOp.{u} 0 ⟶ V} (hF : F ≫ q = MfldOp.proj 0) :
    LeftKanExtendedFromDisks 0 q F := by
  refine ⟨hF, fun M => ?_⟩
  have : InnerFibration (MfldOp.proj.{u} 0) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _
  have : Quasicategory (underlying (MfldOp.proj.{u} 0) : SSet.{u + 1}) := quasicategory_fibre _ _
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre _ _
  let x := IsFactorizationHomology.mfldVertex 0 M
  let U := underlyingMap F hF
  let D := IsFactorizationHomology.diskOver 0 M
  have hD : D = ⊤ := top_unique fun m a _ => by
    show _ ∈ (DiskOp.{u} 0).obj m
    rw [diskOp_zero_eq_top]
    exact trivial
  have : IsIso D.ι := by rw [hD]; exact (Subcomplex.topIso _).isIso_hom
  refine ⟨D.ι ▷ Δ[1] ≫ altSliceOver.cocone x ≫ U, U.app _ x, ?_, rfl,
    isColimitCocone_iff_isColimitCylinder.2
      (isColimitCylinder_precomp_of_isIso D.ι (isColimitCylinder_cocone_comp x U))⟩
  show (D.ι ▷ Δ[1] ≫ altSliceOver.cocone x ≫ U) ≫ _ =
    (D.ι ▷ Δ[1] ≫ altSliceOver.cocone x) ≫ _ ≫ F
  simp only [U, Category.assoc, underlyingMap_ι]

end Zero

end HomologyTheories

end
