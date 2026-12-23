import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The base point of a cotangent vector

## Main results

* `ComplementaryLemmas.RationalPoint.image_injective`: a rational point is determined by its image.
* `ComplementaryLemmas.RationalPoint.isClosed_singleton_image`: rational points are closed.
* `ComplementaryLemmas.CotangentVector.continuous_point`: the base point of a cotangent vector varies
  continuously.
* `ComplementaryLemmas.CotangentVector.isClosed_fiber`: the cotangent vectors at a given rational point
  form a closed set.
-/

universe u

open CategoryTheory IsLocalRing AlgebraicGeometry MonoidalCategory

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [Field k] {X Y : Over (Spec (.of k))}

namespace RationalPoint

/-- A rational point is a section of the structure morphism. -/
theorem left_comp_hom (y : RationalPoint Y) : y.left ≫ Y.hom = 𝟙 (Spec (.of k)) := Over.w y

/-- A rational point factors through the spectrum of a residue field. -/
theorem exists_eq_fromSpecResidueField (y : RationalPoint Y) :
    ∃ a : Y.left.residueField y.image ⟶ .of k,
      Spec.map a ≫ Y.left.fromSpecResidueField y.image = y.left :=
  ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k Y.left y.left⟩

/-- A rational point is determined by the point at which it lies. -/
theorem image_injective : Function.Injective (image : RationalPoint Y → Y.left) := by
  intro y z h
  refine Over.OverMorphism.ext ?_
  obtain ⟨a, ha⟩ := exists_eq_fromSpecResidueField y
  obtain ⟨b, hb⟩ : ∃ b : Y.left.residueField y.image ⟶ .of k,
      Spec.map b ≫ Y.left.fromSpecResidueField y.image = z.left :=
    h ▸ exists_eq_fromSpecResidueField z
  obtain ⟨i, hi⟩ := Spec.map_surjective (Y.left.fromSpecResidueField y.image ≫ Y.hom)
  have h1 : i ≫ a = 𝟙 _ := Spec.map_injective (by
    rw [Spec.map_comp, hi, Spec.map_id, ← left_comp_hom y, ← ha, Category.assoc])
  have h2 : i ≫ b = 𝟙 _ := Spec.map_injective (by
    rw [Spec.map_comp, hi, Spec.map_id, ← left_comp_hom z, ← hb, Category.assoc])
  have h3 : a ≫ i = 𝟙 _ := by
    ext t
    exact a.hom.injective (congrArg (fun f => f.hom (a.hom t)) h1)
  rw [← ha, ← hb, show a = b by rw [← Category.comp_id a, ← h2, reassoc_of% h3]]

/-- Rational points are closed. -/
theorem isClosed_singleton_image (y : RationalPoint Y) : IsClosed {y.image} := by
  have hU : TopologicalSpace.IsOpenCover fun U : Y.left.affineOpens => U.1 :=
    iSup_affineOpens_eq_top Y.left
  refine hU.isClosed_iff_coe_preimage.2 fun U => ?_
  by_cases h : y.image ∈ U.1
  · have : IsAffine U.1 := U.2
    let f : Spec (.of k) ⟶ U.1 := IsOpenImmersion.lift U.1.ι y.left (by
      rintro _ ⟨t, rfl⟩
      rw [Subsingleton.elim t (closedPoint k)]
      exact ⟨⟨y.image, h⟩, rfl⟩)
    have hf : f ≫ U.1.ι = y.left := IsOpenImmersion.lift_fac _ _ _
    have : IsClosedImmersion (f ≫ U.1.ι ≫ Y.hom) := by
      rw [reassoc_of% hf, left_comp_hom]
      infer_instance
    have : IsClosedImmersion f := IsClosedImmersion.of_comp f (U.1.ι ≫ Y.hom)
    have hy : (f (closedPoint k)).1 = y.image :=
      congrArg (fun g : Spec (.of k) ⟶ Y.left => g (closedPoint k)) hf
    refine (congrArg IsClosed (Set.ext fun x => ⟨?_, ?_⟩)).mp f.isClosedEmbedding.isClosed_range
    · rintro ⟨t, rfl⟩
      rw [Subsingleton.elim t (closedPoint k)]
      exact hy
    · exact fun hx => ⟨closedPoint k, Subtype.ext (hy.trans hx.symm)⟩
  · convert isClosed_empty
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    exact fun hx => h (hx ▸ x.2)

/-- The Zariski topology on the rational points is a `T₁` topology. -/
theorem t1Space_zariskiTopology (Y : Over (Spec (.of k))) :
    @T1Space _ (zariskiTopology Y) :=
  @T1Space.mk _ (zariskiTopology Y) fun y => isClosed_induced_iff.2
    ⟨{y.image}, isClosed_singleton_image y, Set.ext fun _ => image_injective.eq_iff⟩

/-- Morphisms act continuously on rational points. -/
theorem continuous_comp (g : X ⟶ Y) :
    @Continuous _ _ (zariskiTopology X) (zariskiTopology Y) fun x : RationalPoint X => x ≫ g :=
  letI := zariskiTopology X
  continuous_induced_rng.2 (g.left.continuous.comp continuous_induced_dom)

end RationalPoint

namespace CotangentVector

/-- The base point of a cotangent vector depends continuously on it. -/
theorem continuous_point :
    @Continuous _ _ _ (RationalPoint.zariskiTopology Y) (point : CotangentVector Y → _) :=
  letI := RationalPoint.zariskiTopology Y
  continuous_iff_isClosed.2 fun _ hZ => isClosed_iff.2 fun X g _ =>
    letI := RationalPoint.zariskiTopology X
    hZ.preimage (RationalPoint.continuous_comp g)

/-- The cotangent vectors at a rational point form a closed set. -/
theorem isClosed_fiber (y : RationalPoint Y) : IsClosed {v : CotangentVector Y | v.point = y} :=
  letI := RationalPoint.zariskiTopology Y
  have := RationalPoint.t1Space_zariskiTopology Y
  (isClosed_singleton (x := y)).preimage continuous_point

end CotangentVector

end ComplementaryLemmas
