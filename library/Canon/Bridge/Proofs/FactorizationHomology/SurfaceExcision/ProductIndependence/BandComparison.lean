/-
Preimage algebras of two functions that agree on an open subset over an interval.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ProductIndependence.PreimageInclusion
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Reparametrisation.Invariance
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.SlabInvertible
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve

/-!
# Functions that agree on a band

Let two functions on a surface agree on an open subset `O`, and let a functor on surfaces invert,
for the intervals inside the range of an increasing map `g`, the inclusions of the traces on `O`
of their preimages in these preimages.  Then the two preimage algebras have equivalent
restrictions along `g`, so they are equivalent if both are algebras on the line, as an algebra
does not depend on the parametrisation.

## Main results

* `FactorizationHomology.Mfld2Op.areNaturallyEquivalentOver_image_restrict`
* `FactorizationHomology.Mfld2Op.areNaturallyEquivalentOver_preimage_of_band`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Set InfinityCat TopologicalSpace

noncomputable section

namespace FactorizationHomology.Mfld2Op

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {F : (Mfld2Op.{u} s).1 ⟶ V}

/-- If a functor inverts the inclusions of the traces on `O` of the preimages of the intervals in
the range of `g`, the preimage algebra of the restriction of `p` to `O` and that of `p` have
equivalent restrictions along `g`. -/
theorem areNaturallyEquivalentOver_image_restrict [hq : IsSymmetricMonoidal q]
    (hF : IsSymMonFunctor (Mfld2Op.{u} s).2 q F) (N : Surface.{u} s) (O : Opens N) (p : C(N, ℝ))
    (p' : C(N.restrict O, ℝ)) (hp' : ∀ x : N.restrict O, p' x = p x.1) (g : ℝ → ℝ)
    (hg : Continuous g) (hm : StrictMono g)
    (hinv : ∀ (U : Set ℝ) (hU : IntervalOp.IsDiscLike univ U),
      IsInvertibleEdge (Edge.mk' (F.app _ (OperadicNerve.edge (singleHom (N.homOfLE
        (inf_le_left : N.preimageOpens p (fun _ => mem_univ _)
            ⟨g '' U, IntervalOp.isDiscLike_image hg hm hU⟩ ⊓ O ≤
          N.preimageOpens p (fun _ => mem_univ _)
            ⟨g '' U, IntervalOp.isDiscLike_image hg hm hU⟩))))))) :
    AreNaturallyEquivalentOver q
      (nerveMap (IntervalOp.imageFunctor.{u} g hg hm) ≫
        (preimage (N.restrict O) univ p' (fun _ => mem_univ _)).1.1 ≫ F)
      (nerveMap (IntervalOp.imageFunctor.{u} g hg hm) ≫
        (preimage N univ p (fun _ => mem_univ _)).1.1 ≫ F) := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine areNaturallyEquivalentOver_comp_preimage_hom hF (N.ofRestrict O) _ p p' _ _
    (fun x => (hp' x).trans (congrArg p (Surface.toContinuousMap_ofRestrict N O x).symm))
    fun X i a ha => ?_
  let W : Opens N := N.preimageOpens p (fun _ => mem_univ _)
    ⟨g '' X.mem i, IntervalOp.isDiscLike_image hg hm (X.down.2 i).2⟩
  obtain ⟨e, he⟩ := N.exists_iso_restrict_restrict O (W ⊓ O)
    ((N.restrict O).preimageOpens p' (fun _ => mem_univ _)
      ⟨g '' X.mem i, IntervalOp.isDiscLike_image hg hm (X.down.2 i).2⟩) (by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(congrArg (fun t => t ∈ g '' X.mem i) (hp' y)).mp hy, y.2⟩
    · rintro ⟨hx, hxO⟩
      exact ⟨⟨x, hxO⟩, (congrArg (fun t => t ∈ g '' X.mem i) (hp' ⟨x, hxO⟩)).mpr hx, rfl⟩)
  have hae : a = e.hom ≫ N.homOfLE (inf_le_left : W ⊓ O ≤ W) := by
    have := Surface.mono_of_hom (N.ofRestrict W)
    refine (cancel_mono (N.ofRestrict W)).1 (ha.trans (he.symm.trans ?_))
    exact (congrArg (e.hom ≫ ·) (N.homOfLE_ofRestrict _)).symm.trans (Category.assoc _ _ _).symm
  have hiso : IsInvertibleEdge (Edge.mk' (F.app _ (OperadicNerve.edge (singleHom e.hom)))) :=
    isInvertibleEdge_of_edge_eq (by rfl) ((isInvertibleEdge_edge_singleHom
      (⟨e.inv, by rw [e.hom_inv_id], by rw [e.inv_hom_id]⟩ :
        Surface.IsIsotopyEquivalence e.hom)).map F)
  rw [hae]
  exact (isInvertibleEdge_map_comp_iff F _ _ hiso).2 (hinv _ (X.down.2 i).2)

/-- Two functions that agree on an open subset, which is large in the preimages of the intervals
in the range of `g`, give equivalent algebras on the line. -/
theorem areNaturallyEquivalentOver_preimage_of_band [hq : IsSymmetricMonoidal q]
    (hF : IsSymMonFunctor (Mfld2Op.{u} s).2 q F) (N : Surface.{u} s) (O : Opens N)
    (p p' : C(N, ℝ)) (hA : IsE1Algebra q ((preimage N univ p (fun _ => mem_univ _)).1.1 ≫ F))
    (hA' : IsE1Algebra q ((preimage N univ p' (fun _ => mem_univ _)).1.1 ≫ F))
    (heq : ∀ x ∈ O, p' x = p x) (g : ℝ → ℝ) (hg : Continuous g) (hm : StrictMono g)
    (hinv : ∀ (U : Set ℝ) (hU : IntervalOp.IsDiscLike univ U),
      IsInvertibleEdge (Edge.mk' (F.app _ (OperadicNerve.edge (singleHom (N.homOfLE
        (inf_le_left : N.preimageOpens p (fun _ => mem_univ _)
            ⟨g '' U, IntervalOp.isDiscLike_image hg hm hU⟩ ⊓ O ≤
          N.preimageOpens p (fun _ => mem_univ _)
            ⟨g '' U, IntervalOp.isDiscLike_image hg hm hU⟩)))))))
    (hinv' : ∀ (U : Set ℝ) (hU : IntervalOp.IsDiscLike univ U),
      IsInvertibleEdge (Edge.mk' (F.app _ (OperadicNerve.edge (singleHom (N.homOfLE
        (inf_le_left : N.preimageOpens p' (fun _ => mem_univ _)
            ⟨g '' U, IntervalOp.isDiscLike_image hg hm hU⟩ ⊓ O ≤
          N.preimageOpens p' (fun _ => mem_univ _)
            ⟨g '' U, IntervalOp.isDiscLike_image hg hm hU⟩))))))) :
    AreNaturallyEquivalentOver q ((preimage N univ p (fun _ => mem_univ _)).1.1 ≫ F)
      ((preimage N univ p' (fun _ => mem_univ _)).1.1 ≫ F) := by
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  let r : C(N.restrict O, ℝ) := p.comp ⟨Subtype.val, continuous_subtype_val⟩
  have h := areNaturallyEquivalentOver_image_restrict hF N O p r (fun _ => rfl) g hg hm hinv
  have h' := areNaturallyEquivalentOver_image_restrict hF N O p' r
    (fun x => (heq x.1 x.2).symm) g hg hm hinv'
  exact (Bridge.areNaturallyEquivalentOver_imageFunctor hA g hg hm).trans_of_nerve
    ((h.symm_of_nerve.trans_of_nerve h').trans_of_nerve
      (Bridge.areNaturallyEquivalentOver_imageFunctor hA' g hg hm).symm_of_nerve)

end FactorizationHomology.Mfld2Op

end
