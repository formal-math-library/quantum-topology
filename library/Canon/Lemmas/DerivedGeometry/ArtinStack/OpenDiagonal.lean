import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.SmoothPoints.CommonRefinement
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# The diagonal of an open part of a prestack

The diagonal of an open part of a prestack is the base change of the diagonal of the prestack to the
pairs of points of that part.  So it is affine if the diagonal of the prestack is, and the base
change of the latter to a pair of points of the part is affine if the diagonal of the part is.

## Main results

* `DerivedGeometry.HasAffineDiagonal.fullSubcomplex_ι_comp`: open parts.
* `DerivedGeometry.exists_isStronglyInitial_diagonal_of_mem`: pairs of points of an open part.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat

noncomputable section

namespace DerivedGeometry

variable {B U Y : SSet.{u}}

/-- The diagonal of a part of a prestack is the base change of its diagonal. -/
theorem isPullback_diagonal_of_mono (ι : U ⟶ Y) [Mono ι] (q : Y ⟶ B) :
    IsPullback ι (pullback.diagonal (ι ≫ q)) (pullback.diagonal q)
      (pullback.map (ι ≫ q) (ι ≫ q) q q ι ι (𝟙 B) (Category.comp_id _) (Category.comp_id _)) := by
  let m := pullback.map (ι ≫ q) (ι ≫ q) q q ι ι (𝟙 B) (Category.comp_id _) (Category.comp_id _)
  have h₁ : m ≫ pullback.fst q q = pullback.fst _ _ ≫ ι := pullback.lift_fst _ _ _
  have h₂ : m ≫ pullback.snd q q = pullback.snd _ _ ≫ ι := pullback.lift_snd _ _ _
  refine ⟨⟨pullback.hom_ext ?_ ?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => s.snd ≫ pullback.fst (ι ≫ q) (ι ≫ q)) (fun s => ?_) (fun s => ?_)
    fun s t ht _ => ?_⟩⟩
  · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id]
    rw [h₁, pullback.diagonal_fst_assoc]
  · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
    rw [h₂, pullback.diagonal_snd_assoc]
  · have h := s.condition =≫ pullback.fst q q
    rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc, h₁] at h
    rw [Category.assoc, ← h]
  · have h := (s.condition =≫ pullback.fst q q).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (s.fst ≫ ·) ((pullback.diagonal_fst q).trans
        (pullback.diagonal_snd q).symm)).trans
          ((Category.assoc _ _ _).symm.trans (s.condition =≫ pullback.snd q q))))
    rw [Category.assoc, Category.assoc, h₁, h₂, ← Category.assoc, ← Category.assoc,
      cancel_mono] at h
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, pullback.diagonal_snd, Category.comp_id, h]
  · have h := s.condition =≫ pullback.fst q q
    rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc, h₁] at h
    rw [← cancel_mono ι, ht, Category.assoc, ← h]

variable [Quasicategory B] {q : Y ⟶ B} (hq : SSet.leftFibrations q) {P : Set (Y _⦋0⦌)}
  (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P)
include hq hP

/-- **Open parts of a prestack with affine diagonal** have affine diagonal. -/
theorem HasAffineDiagonal.fullSubcomplex_ι_comp (h : HasAffineDiagonal q) :
    HasAffineDiagonal ((InfinityCat.fullSubcomplex Y P).ι ≫ q) := by
  have hι := leftFibrations_fullSubcomplex_ι P hP
  have hιq : SSet.leftFibrations ((InfinityCat.fullSubcomplex Y P).ι ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hι hq
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hq)
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hιq)
  exact (hasAffineDiagonal_iff hιq).2 (((hasAffineDiagonal_iff hq).1 h).of_isPullback
    (isPullback_diagonal_of_mono _ q)
    (MorphismProperty.pullbackMap (P := leftHornInclusions.{u}.rlp) hι hι rfl rfl))

/-- **Pairs of points of an open part with affine diagonal.** The base change of the diagonal to
such a pair is affine. -/
theorem exists_isStronglyInitial_diagonal_of_mem
    (h : HasAffineDiagonal ((InfinityCat.fullSubcomplex Y P).ι ≫ q))
    {z : (fibreProduct q q : SSet.{u}) _⦋0⦌} (h₁ : z.1.1 ∈ P) (h₂ : z.1.2 ∈ P) :
    ∃ c : (pointFibreProduct (diagonal q) z : SSet.{u}) _⦋0⦌, IsStronglyInitial c := by
  let ι := (InfinityCat.fullSubcomplex Y P).ι
  have hι := leftFibrations_fullSubcomplex_ι P hP
  have hιq : SSet.leftFibrations (ι ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hι hq
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hq)
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hιq)
  let e := (isPullback_fibreProduct q q).isoPullback
  have he₁ : e.hom ≫ pullback.fst q q = (fibreProduct q q).ι ≫ fst _ _ :=
    IsPullback.isoPullback_hom_fst _
  have he₂ : e.hom ≫ pullback.snd q q = (fibreProduct q q).ι ≫ snd _ _ :=
    IsPullback.isoPullback_hom_snd _
  have : Quasicategory (fibreProduct q q : SSet.{u}) :=
    quasicategory_of_leftFibrations (MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
      (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
        (isPullback_fibreProduct q q).flip hq) hq)
  have he : diagonal q ≫ e.hom = pullback.diagonal q := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, he₁, pullback.diagonal_fst]
      rfl
    · rw [Category.assoc, he₂, pullback.diagonal_snd]
      rfl
  let m := pullback.map (ι ≫ q) (ι ≫ q) q q ι ι (𝟙 B) (Category.comp_id _) (Category.comp_id _)
  obtain ⟨w, hw₁, hw₂⟩ := exists_pullback_vertex (ι ≫ q) (ι ≫ q)
    ⟨z.1.1, (vertex_mem_fullSubcomplex_iff _).2 h₁⟩ ⟨z.1.2, (vertex_mem_fullSubcomplex_iff _).2 h₂⟩
    z.2
  have hmw : m.app _ w = e.hom.app _ z := by
    refine yonedaEquiv.symm.injective (pullback.hom_ext (yonedaEquiv.injective ?_)
      (yonedaEquiv.injective ?_)) <;>
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · exact (congrArg (fun f : pullback (ι ≫ q) (ι ≫ q) ⟶ Y => f.app (op ⦋0⦌) w)
        (pullback.lift_fst _ _ _ : m ≫ pullback.fst q q = _)).trans ((congrArg (ι.app _) hw₁).trans
          (congrArg (fun f : (fibreProduct q q : SSet.{u}) ⟶ Y => f.app (op ⦋0⦌) z) he₁).symm)
    · exact (congrArg (fun f : pullback (ι ≫ q) (ι ≫ q) ⟶ Y => f.app (op ⦋0⦌) w)
        (pullback.lift_snd _ _ _ : m ≫ pullback.snd q q = _)).trans ((congrArg (ι.app _) hw₂).trans
          (congrArg (fun f : (fibreProduct q q : SSet.{u}) ⟶ Y => f.app (op ⦋0⦌) z) he₂).symm)
  rw [exists_isStronglyInitial_pointFibreProduct_iff_underObjects,
    exists_isStronglyInitial_underObjects_iff_of_isPullback (l' := 𝟙 Y) (l := e.hom)
      (f := pullback.diagonal q) (IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, he]⟩)
      (MorphismProperty.rlp_of_isIso _ e.hom), ← hmw]
  exact (exists_isStronglyInitial_underObjects_iff_of_isPullback (isPullback_diagonal_of_mono ι q)
    (MorphismProperty.pullbackMap (P := leftHornInclusions.{u}.rlp) hι hι rfl rfl) w).1
      (isAffineMorphism_iff_forall_underObjects.1 ((hasAffineDiagonal_iff hιq).1 h) w)

end DerivedGeometry

end
