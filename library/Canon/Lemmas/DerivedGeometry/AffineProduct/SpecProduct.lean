import Canon.Lemmas.DerivedGeometry.AffineProduct.DGCoproduct
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.Corepresenting

/-!
# The spectrum of a tensor product is the product of the spectra

When dg algebras model animated algebras, the tensor product of two semifree algebras over the
ground ring gives the product of their affine prestacks: the points of the product are corepresented
over animated algebras by the coproduct of the two algebras.

## Main results

* `DerivedGeometry.Prestack.exists_isTensorModel_isProduct`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The dg points of two prestacks over a common dg algebra are the fibre product of the pairs
of points and the dg algebras over animated algebras. -/
theorem isPullback_pairs_dgPoints (X Y : Prestack k) :
    IsPullback
      (pullback.map (dgPoints.algebra X) (dgPoints.algebra Y) X.proj Y.proj
        ((dgPoints X).ι ≫ fst _ _) ((dgPoints Y).ι ≫ fst _ _) (toAnimated k)
        (isPullback_dgPoints X).w.symm (isPullback_dgPoints Y).w.symm)
      (pullback.fst _ _ ≫ dgPoints.algebra X) (pullback.fst _ _ ≫ X.proj) (toAnimated k) := by
  refine IsPullback.mk' (by
    rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc,
      ← Category.assoc (dgPoints X).ι, (isPullback_dgPoints X).w]
    simp only [Category.assoc])
    (fun C a b h₁ h₂ => ?_) fun C a b w => ?_
  · have e₁ := h₁ =≫ pullback.fst _ _
    have e₂ := h₁ =≫ pullback.snd _ _
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd] at e₁ e₂
    have h₃ := h₂
    rw [pullback.condition] at h₃
    refine pullback.hom_ext ((isPullback_dgPoints X).hom_ext ?_ ?_)
      ((isPullback_dgPoints Y).hom_ext ?_ ?_)
    · simpa only [Category.assoc] using e₁
    · simpa only [Category.assoc] using h₂
    · simpa only [Category.assoc] using e₂
    · simpa only [Category.assoc] using h₃
  · have w₂ : (a ≫ pullback.snd X.proj Y.proj) ≫ Y.proj = b ≫ toAnimated k := by
      rw [Category.assoc, ← pullback.condition]
      exact w
    refine ⟨pullback.lift ((isPullback_dgPoints X).lift (a ≫ pullback.fst _ _) b
      ((Category.assoc _ _ _).trans w)) ((isPullback_dgPoints Y).lift _ b w₂)
      ((IsPullback.lift_snd _ _ _ _).trans (IsPullback.lift_snd _ _ _ _).symm), ?_, ?_⟩
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, IsPullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, IsPullback.lift_fst]
    · rw [pullback.lift_fst_assoc, IsPullback.lift_snd]

/-- When dg algebras model animated algebras, every two dg algebras have a tensor product whose
spectrum is the product of theirs. -/
theorem exists_isTensorModel_isProduct [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
    (R S : (DGAlgebra k) _⦋0⦌) :
    ∃ (T : (DGAlgebra k) _⦋0⦌)
      (p : SpecHom ((toAnimated k).app _ T) ((toAnimated k).app _ R))
      (q : SpecHom ((toAnimated k).app _ T) ((toAnimated k).app _ S)),
      IsTensorModel R S T ∧ IsProduct p q := by
  obtain ⟨a, rfl⟩ : ∃ a, R = algebraVertex a :=
    ⟨algebraOf R, CoherentNerve.eq_vertexOf_obj R⟩
  obtain ⟨b, rfl⟩ : ∃ b, S = algebraVertex b :=
    ⟨algebraOf S, CoherentNerve.eq_vertexOf_obj S⟩
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  obtain ⟨w, hw, hwT⟩ := exists_isStronglyInitial_slices a b
  let X := Spec ((toAnimated k).app _ (algebraVertex a))
  let Y := Spec ((toAnimated k).app _ (algebraVertex b))
  have hX : SSet.leftFibrations (dgPoints.algebra X) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints X) X.2
  have hY : SSet.leftFibrations (dgPoints.algebra Y) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  obtain ⟨z', hz', hz'T⟩ := SSet.leftFibrations.exists_isStronglyInitial_pullback
    (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _) hX hY
    (HomInitial.isStronglyInitial_identity (algebraVertex a))
    (HomInitial.isStronglyInitial_identity (algebraVertex b))
    (isStronglyInitial_dgPoint_of_point hT X (y := Spec.dgIdentityPoint (algebraVertex a))
      (HomInitial.isStronglyInitial_identity _))
    (isStronglyInitial_dgPoint_of_point hT Y (y := Spec.dgIdentityPoint (algebraVertex b))
      (HomInitial.isStronglyInitial_identity _))
    (SSet.yonedaEquiv_const (algebraVertex a)).symm (SSet.yonedaEquiv_const (algebraVertex b)).symm
    hw
  have hQ := SSet.leftFibrations.fst_comp_pullback X.2 Y.2
  obtain ⟨-, -, G, -, hG⟩ := id hT
  have sq := isPullback_pairs_dgPoints X Y
  have ht := ((InfinityCat.isCoCartesianFibration_of_leftFibrations
    hQ).exists_isEquivalence_lift_of_isPullback sq hT hG.symm).1
  have hz := ht.isStronglyInitial_app hz'
  obtain ⟨f, hf, hfz⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hQ
    (Spec ((toAnimated k).app _ (algebraVertex (tensorSemifree a b)))).proj
    (HomInitial.isStronglyInitial_identity
      ((toAnimated k).app _ (algebraVertex (tensorSemifree a b)))) _
    ((congrArg (fun φ => φ.app _ z') sq.w).trans
      ((congrArg ((toAnimated k).app _) (hz'T.trans hwT)).trans
        (SSet.yonedaEquiv_const _).symm))
  refine ⟨algebraVertex (tensorSemifree a b),
    ObjectProperty.homMk (Over.homMk (f ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans hf)),
    ObjectProperty.homMk (Over.homMk (f ≫ pullback.snd _ _) ?_), ⟨Iso.refl _⟩, ?_⟩
  · rw [Category.assoc, ← pullback.condition]
    exact hf
  · refine (congrArg InfinityCat.IsEquivalence (pullback.hom_ext ?_ ?_ :
      pullback.lift _ _ _ = f)).mpr (SSet.leftFibrations.isEquivalence_of_isStronglyInitial
        (Spec _).2 hQ f hf (HomInitial.isStronglyInitial_identity _) (hfz.symm ▸ hz))
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _

end DerivedGeometry.Prestack
