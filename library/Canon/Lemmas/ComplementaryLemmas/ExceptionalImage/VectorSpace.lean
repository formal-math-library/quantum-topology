import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.CompactFibres
import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.Existence
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Existence of exceptional inverse images on closed subspaces of vector spaces

A vector space of finite dimension is the complement of a point in a sphere. So the exceptional
inverse image from the point to a space `X` exists if `X` is a closed subspace of a vector space of
finite dimension.

## Main results

* `ComplementaryLemmas.nonempty_exceptionalInverseImage_from`
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology TopCat.Sheaf TopCat.Sheaf.Microlocal
open MicrolocalSheaf.Transform

noncomputable section

namespace ComplementaryLemmas

variable (k : Type u) [Field k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} k))]
  (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The exceptional inverse image from the point to a vector space exists. -/
theorem nonempty_exceptionalInverseImage_vectorSpace :
    Nonempty (ExceptionalInverseImage k (TopCat.isTerminalPUnit.from (TopCat.of V))) := by
  let _ := HasDerivedCategory.standard (ModuleCat.{u} k)
  let ι := ULift.{u} (Fin (Module.finrank ℝ V + 1))
  let E := EuclideanSpace ℝ ι
  let P := TopCat.of PUnit.{u + 1}
  have : Subsingleton P := inferInstanceAs (Subsingleton PUnit.{u + 1})
  let φ : OnePoint V ≃ₜ Metric.sphere (0 : E) 1 := onePointEquivSphereOfFinrankEq (by simp [ι])
  let i : TopCat.of (OnePoint V) ⟶ base E P := TopCat.ofHom
    ⟨fun z ↦ ((φ z).1, PUnit.unit), by fun_prop⟩
  have hi : IsClosedEmbedding i := i.hom.continuous.isClosedEmbedding fun z z' h ↦
    φ.injective (Subtype.ext (congrArg Prod.fst h))
  let U : Opens (TopCat.of (OnePoint V)) := ⟨{OnePoint.infty}ᶜ, isOpen_compl_singleton⟩
  have := isLeftAdjoint_rightDerivedPlus_properPushforward (k := k) (Y := P) PUnit.unit
    (i ≫ fibreProj E P) (isLeftAdjoint_directImagePlus_comp_fibreProj k hi fun z ↦
      (mem_sphere_zero_iff_norm.1 (φ z).2).le) (U := U) rfl
  obtain ⟨a⟩ := nonempty_exceptionalInverseImage_of_plus (k := k) (Y := P) PUnit.unit
    (U.inclusion' ≫ i ≫ fibreProj E P)
  let c : TopCat.of V ⟶ (Opens.toTopCat _).obj U := TopCat.ofHom
    ⟨fun x ↦ ⟨x, OnePoint.coe_ne_infty x⟩, OnePoint.continuous_coe.subtype_mk _⟩
  have hc : IsHomeomorph c := isHomeomorph_iff_isEmbedding_surjective.2
    ⟨.of_comp c.hom.continuous continuous_subtype_val OnePoint.isOpenEmbedding_coe.isEmbedding,
      fun ⟨x, hx⟩ ↦ ((OnePoint.ne_infty_iff_exists).1 hx).imp fun _ h ↦ Subtype.ext h⟩
  rw [TopCat.isTerminalPUnit.hom_ext (TopCat.isTerminalPUnit.from (TopCat.of V))
    (c ≫ U.inclusion' ≫ i ≫ fibreProj E P)]
  exact ⟨exceptionalInverseImageRestrict hc.isClosedEmbedding a hc.isOpenEmbedding⟩

variable {k V}

/-- The exceptional inverse image from the point to a closed subspace of a vector space exists. -/
theorem nonempty_exceptionalInverseImage_from {X : TopCat.{u}} {i : X ⟶ TopCat.of V}
    (hi : IsClosedEmbedding i) :
    Nonempty (ExceptionalInverseImage k (TopCat.isTerminalPUnit.from X)) := by
  obtain ⟨a⟩ := nonempty_exceptionalInverseImage_vectorSpace k V
  rw [TopCat.isTerminalPUnit.hom_ext (TopCat.isTerminalPUnit.from X)
    (i ≫ TopCat.isTerminalPUnit.from _)]
  exact nonempty_exceptionalInverseImage_of_isClosedEmbedding hi a

end ComplementaryLemmas
