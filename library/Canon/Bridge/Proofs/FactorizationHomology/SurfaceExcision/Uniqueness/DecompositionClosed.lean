/-
The surfaces at which a transformation of functors on surfaces is invertible.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.CollarExcision
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Glue
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.UnionInvertible
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.Tracks
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.PreimageMonoidal

/-!
# The surfaces at which a transformation is invertible

Let `h` be a transformation over finite pointed sets between symmetric monoidal functors on
surfaces.  It is invertible at a family as soon as it is at the members, and at a disjoint union
as soon as it is at the summands.  If both functors invert the embeddings of the plane in
contractible surfaces and send the inclusions of the preimages at a collar-gluing to colimit
cocones, and if it is invertible at the plane, then the surfaces at which it is invertible are
closed under decomposition.

## Main results

* `FactorizationHomology.Bridge.isEquivalenceEdge_track_vertex`
* `FactorizationHomology.Bridge.isDecompositionClosed_track`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge

open InfinityCat.OperadicNerve

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [hq : IsSymmetricMonoidal q]
  {F G : (Mfld2Op.{u} s).1 ⟶ V} {h : (Mfld2Op.{u} s).1 ⊗ Δ[1] ⟶ V}
  (hF : IsSymMonFunctor (Mfld2Op.{u} s).2 q F) (hG : IsSymMonFunctor (Mfld2Op.{u} s).2 q G)
  (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G) (hb : h ≫ q = fst _ _ ≫ (Mfld2Op.{u} s).2)

include hF hG h₀ h₁ hb

/-- A transformation between symmetric monoidal functors on surfaces that is invertible at the
members of a family is invertible at the family. -/
theorem isEquivalenceEdge_track_vertex
    (X : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s))
    (H : ∀ i, IsEquivalenceEdge_o (Edge.mk' (track h (Mfld2Op.pt (X.2 i))))) :
    IsEquivalenceEdge_o (Edge.mk' (track h (OperadicNerve.vertex X))) := by
  refine isEquivalenceEdge_track_of_forall_rho hb _ (OperadicNerve.proj_app_vertex X) fun i => ?_
  obtain ⟨r, -, -, hri, hrc⟩ := exists_rho X i
  refine ⟨OperadicNerve.edge r, δ_one_edge r,
    (proj_app_edge r).trans (congrArg ComposableArrows.mk₁ hri), h₀.symm ▸ hF.2 _ hrc,
    h₁.symm ▸ hG.2 _ hrc, ?_⟩
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (congrArg (track h) ?_) (H i)
  exact (δ_zero_edge r).symm

/-- A transformation that is invertible at the start of a coCartesian edge is invertible at its
end. -/
theorem isEquivalenceEdge_track_of_edge {a : (Mfld2Op.{u} s).1 _⦋1⦌}
    (ha : IsCoCartesianEdge (Mfld2Op.{u} s).2 a)
    (H : IsEquivalenceEdge_o (Edge.mk' (track h ((Mfld2Op.{u} s).1.δ 1 a)))) :
    IsEquivalenceEdge_o (Edge.mk' (track h ((Mfld2Op.{u} s).1.δ 0 a))) :=
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  isEquivalenceEdge_track_of_isCoCartesianEdge hq.isCoCartesianFibration.1 hb a
    (h₀.symm ▸ hF.2 _ ha) (h₁.symm ▸ hG.2 _ ha) H

/-- A transformation that is invertible at the summands of a disjoint union is invertible at
it. -/
theorem isEquivalenceEdge_track_of_isDisjointUnion {n : ℕ} {N : Fin n → Surface.{u} s}
    {S : Surface.{u} s} {inc : ∀ i, N i ⟶ S}
    (hS : IsDisjointUnion (Surface.forget.{u} s) N S inc)
    (H : ∀ i, IsEquivalenceEdge_o (Edge.mk' (track h (Mfld2Op.pt (N i))))) :
    IsEquivalenceEdge_o (Edge.mk' (track h (Mfld2Op.pt S))) := by
  obtain ⟨c, -, hc⟩ := exists_union (hC := Surface.continuous_comp.{u} s) hS
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (congrArg (track h) (δ_zero_edge c))
    (isEquivalenceEdge_track_of_edge hF hG h₀ h₁ hb hc ?_)
  exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (congrArg (track h) (δ_one_edge c).symm)
    (isEquivalenceEdge_track_vertex hF hG h₀ h₁ hb ⟨n, N⟩ H)

/-- A transformation that is invertible at the members of a finite clopen partition of a surface
is invertible at the surface. -/
theorem isEquivalenceEdge_track_of_partition (M : Surface.{u} s) {n : ℕ} (U : Fin n → Opens M)
    (hd : Pairwise (Function.onFun Disjoint fun i => (U i : Set M)))
    (hc : (⋃ i, (U i : Set M)) = Set.univ)
    (H : ∀ i, IsEquivalenceEdge_o (Edge.mk' (track h (Mfld2Op.pt (M.restrict (U i)))))) :
    IsEquivalenceEdge_o (Edge.mk' (track h (Mfld2Op.pt M))) := by
  have hW := isEquivalenceEdge_track_of_isDisjointUnion hF hG h₀ h₁ hb
    (Surface.isDisjointUnion_homOfLE M U ⊤ (fun _ => le_top) hd
      (fun x _ => hc.symm ▸ Set.mem_univ x)) H
  obtain ⟨ψ, hψ⟩ := Surface.exists_comp_eq_of_range_subset (M.ofRestrict ⊤) (𝟙 M) <| by
    rintro x -
    exact ⟨⟨x, trivial⟩, Surface.forget_map_ofRestrict M ⊤ ⟨x, trivial⟩⟩
  have := Surface.mono_of_hom (M.ofRestrict ⊤)
  have : IsIso (M.ofRestrict ⊤) := ⟨ψ, by
    rw [← cancel_mono (M.ofRestrict ⊤), Category.assoc, hψ, Category.comp_id, Category.id_comp],
    hψ⟩
  exact isEquivalenceEdge_track_of_isDisjointUnion hF hG h₀ h₁ hb (n := 1)
    (inc := fun _ => M.ofRestrict ⊤)
    (isDisjointUnion_of_unique _ (Surface.continuous_comp.{u} s)) fun _ => hW

/-- **A transformation between two functors with the properties of excision is invertible at a
class of surfaces that is closed under decomposition.** -/
theorem isDecompositionClosed_track
    (hU : ∀ U : Surface.{u} s, ContractibleSpace U →
      ∃ e : SSet.Edge (Mfld2Op.pt (Surface.plane.{u} s)) (Mfld2Op.pt U),
        AreNaturallyEquivalentOver q (yonedaEquiv.symm e.edge ≫ F)
          (SSet.const (Mfld2Op.pt U) ≫ F) ∧
        AreNaturallyEquivalentOver q (yonedaEquiv.symm e.edge ≫ G)
          (SSet.const (Mfld2Op.pt U) ≫ G))
    (hplane : IsEquivalenceEdge_o (Edge.mk' (track h (Mfld2Op.pt (Surface.plane.{u} s)))))
    (hcol : ∀ (M : Surface.{u} s) (f : C(M, ℝ)) (hf : M.IsCollarGluing f) (Y : Type u)
      [TopologicalSpace Y] (g : M.collar hf ≃ₜ Y × ℝ), M.IsCollarTrivialization f g →
      ∀ T, T = F ∨ T = G →
      ∀ (k : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶
          (underlying q : SSet.{u + 1})) (x : (underlying q : SSet.{u + 1}) _⦋0⦌),
        k ≫ (underlying q).ι = (Mfld2Op.preimage M (Set.Icc (-1) 1) f hf.1).2.1 ≫ T →
        ι₁ ≫ k = SSet.const x →
        IsColimitCocone (nerveMap IntervalOp.Disc.containsEnds.ι ▷ Δ[1] ≫ k) x) :
    IsDecompositionClosed fun M : Surface.{u} s =>
      IsEquivalenceEdge_o (Edge.mk' (track h (Mfld2Op.pt M))) := by
  have hin := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine ⟨fun M hM => ?_, fun M n U hd hc H =>
    isEquivalenceEdge_track_of_partition hF hG h₀ h₁ hb M U hd hc H,
    fun M f hf Y _ g hg H => ?_⟩
  · obtain ⟨e, heF, heG⟩ := hU M hM
    have hcc : ∀ T, AreNaturallyEquivalentOver q (yonedaEquiv.symm e.edge ≫ T)
        (SSet.const (Mfld2Op.pt M) ≫ T) → IsCoCartesianEdge q (T.app _ e.edge) := fun T hT => by
      rw [SSet.const_comp, yonedaEquiv_symm_comp] at hT
      exact isCoCartesianEdge_of_isEquivalenceEdge hin
        (isEquivalenceEdge_of_areNaturallyEquivalentOver_const _ _ hT)
    have := isEquivalenceEdge_track_of_isCoCartesianEdge hin hb e.edge (h₀.symm ▸ hcc F heF)
      (h₁.symm ▸ hcc G heG) (by rw [e.src_eq]; exact hplane)
    rw [e.tgt_eq] at this
    exact this
  obtain ⟨kF, xF, hkF, hxF, hF'⟩ := exists_preimageCocone_lift hF M (Set.Icc (-1) 1) f hf.1
  obtain ⟨kG, xG, hkG, hxG, hG'⟩ := exists_preimageCocone_lift hG M (Set.Icc (-1) 1) f hf.1
  let J := nerveMap IntervalOp.Disc.containsEnds.{u}.ι
  refine isEquivalenceEdge_track_of_isColimitCocone hb
    (J ▷ Δ[1] ≫ (Mfld2Op.preimage M (Set.Icc (-1) 1) f hf.1).2.1) ?_ (Mfld2Op.proj_pt M) ?_
    (hcol M f hf Y g hg F (Or.inl rfl) kF xF hkF hxF)
    (hcol M f hf Y g hg G (Or.inr rfl) kG xG hkG hxG)
    (by rw [Category.assoc, hkF, h₀, Category.assoc])
    (by rw [Category.assoc, hkG, h₁, Category.assoc]) (h₀ ▸ hF') (h₁ ▸ hG') fun a => ?_
  · rw [Category.assoc, (Mfld2Op.preimage M (Set.Icc (-1) 1) f hf.1).2.2.1,
      Mfld2Op.const_pt_comp_proj, SSet.comp_const]
  · rw [ι₁_comp_assoc]
    refine Eq.trans (congrArg (J ≫ ·) ?_) (SSet.comp_const _ _)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Mfld2Op.ofNerve s)
      (InfinityCat.ι₁_nerveCocone (Mfld2Op.preimage.cocone M f hf.1)))).trans (SSet.const_comp _ _)
  · obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective a
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (congrArg (track h) ?_)
      (H ⟨U.obj.down.1, U.obj.down.2⟩)
    exact _root_.CoherentNerve.vertex_ext rfl

end FactorizationHomology.Bridge

end
