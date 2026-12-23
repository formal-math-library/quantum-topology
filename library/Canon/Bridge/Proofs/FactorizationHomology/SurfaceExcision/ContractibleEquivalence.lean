/-
Left Kan extensions from the disks are constant on contractible surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ContractiblePlane
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.UnionInvertible
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.InteriorEquivalence
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.PlaneIsotopy
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# Embeddings of the plane in contractible surfaces

The interior of a contractible surface is the image of an embedding of the plane, which a left
Kan extension from the disks takes to an equivalence.  Every other embedding of the plane in the
surface is this one after an embedding of the plane in itself, which has an inverse up to
isotopy.

## Main results

* `FactorizationHomology.Mfld2Op.isInvertibleEdge_map_edge_of_contractible`: every embedding of
  the plane in a contractible surface is taken to an equivalence.
* `FactorizationHomology.Mfld2Op.areNaturallyEquivalentOver_const_of_contractible`: the same
  for edges over the identity of `⟨1⟩`, as a natural equivalence with the identity of the value.
-/

universe u v

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Mfld2Op

variable {s : Bool} {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1})
  (F : (Mfld2Op.{u} s).1 ⟶ V)

/-- A functor on surfaces that is a left Kan extension from the disks takes every embedding of
the plane in a contractible surface to an equivalence. -/
theorem isInvertibleEdge_map_edge_of_contractible [Quasicategory V]
    (hF : F ≫ q = (Mfld2Op.{u} s).2) (hK : IsLeftKanExtendedFromDisk2.{u, v} s false q F)
    {U : Surface.{u} s} [Small.{v} U] [Small.{v} (Surface.plane.{u} s)] [ContractibleSpace U]
    (g : Surface.plane.{u} s ⟶ U) :
    IsInvertibleEdge (Edge.mk' (F.app _ (OperadicNerve.edge (singleHom g)))) := by
  obtain ⟨f, hf⟩ := Surface.exists_hom_plane_range_eq_interior U
  obtain ⟨k, rfl⟩ := Surface.exists_comp_eq_of_range_subset f g
    (hf ▸ Surface.Hom.range_subset_interior Surface.isInteriorPoint_plane g)
  have h₀ : IsInvertibleEdge (Edge.mk' (F.app _ (OperadicNerve.edge (singleHom f)))) :=
    isInvertibleEdge_of_edge_eq (by rfl)
      (isInvertibleEdge_map_edge_of_interior_subset q F hF hK f hf.ge)
  have h₂ : IsInvertibleEdge (Edge.mk' (F.app _ (OperadicNerve.edge (singleHom k)))) :=
    isInvertibleEdge_of_edge_eq (by rfl) ((isInvertibleEdge_edge_singleHom
      (Surface.isIsotopyEquivalence_of_surjective (𝟙 _)
        (fun x => ⟨x, by rw [Surface.Hom.toContinuousMap_id]; rfl⟩) k)).map F)
  obtain ⟨t, ht₂, ht₀, ht₁⟩ := OperadicNerve.exists_triangle_comp (singleHom k) (singleHom f)
  have hd : ∀ (i : Fin 3) (e : (Mfld2Op.{u} s).1 _⦋1⦌), (Mfld2Op.{u} s).1.δ i t = e →
      V.δ i (F.app _ t) = F.app _ e := fun i e h =>
    (δ_naturality_apply F i t).symm.trans (congrArg _ h)
  rw [← hd 2 _ ht₂] at h₂
  rw [← hd 0 _ ht₀] at h₀
  rw [← singleHom_comp, ← hd 1 _ ht₁]
  simp only [isInvertibleEdge_iff_isEquivalenceEdge] at h₀ h₂ ⊢
  exact (Canon.isEquivalenceEdge_triangle _ h₀).1 h₂

/-- A functor on surfaces that is a left Kan extension from the disks takes every edge over the
identity of `⟨1⟩` from the plane to a contractible surface to an equivalence. -/
theorem areNaturallyEquivalentOver_const_of_contractible [Quasicategory V]
    (hF : F ≫ q = (Mfld2Op.{u} s).2) (hK : IsLeftKanExtendedFromDisk2.{u, v} s false q F)
    {U : Surface.{u} s} [Small.{v} U] [Small.{v} (Surface.plane.{u} s)] [ContractibleSpace U]
    (e : SSet.Edge (Mfld2Op.pt (Surface.plane.{u} s)) (Mfld2Op.pt U))
    (he : yonedaEquiv.symm e.edge ≫ (Mfld2Op.{u} s).2 =
      SSet.const (Mfld2Op.pt U) ≫ (Mfld2Op.{u} s).2) :
    AreNaturallyEquivalentOver q (yonedaEquiv.symm e.edge ≫ F)
      (SSet.const (Mfld2Op.pt U) ≫ F) := by
  obtain ⟨g, hg⟩ := exists_edge_eq_singleHom e he
  have : SSet.InnerFibration q := innerFibration_of_quasicategory_nerve q
  exact areNaturallyEquivalentOver_const_of_isInvertibleEdge q F hF e
    (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (F.app _ (OperadicNerve.edge (singleHom g)))) (congrArg (F.app _) hg.symm)
      (isInvertibleEdge_map_edge_of_contractible q F hF hK g)) he

end FactorizationHomology.Mfld2Op
