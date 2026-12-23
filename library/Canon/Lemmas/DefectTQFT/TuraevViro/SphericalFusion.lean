import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.PivotalRigid
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.Lemmas.TensorCat.TracePairing
import Canon.TensorCat.SphericalFusion

/-!
# Spherical fusion categories are finite semisimple spherical categories

Over an algebraically closed field a spherical fusion category, given by its right duals and its
pivotal structure, is a finite semisimple spherical category in the sense of Barrett and Westbury.

* `TensorCat.IsSphericalFusion.isFiniteSemisimpleSpherical`
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

/-- A spherical fusion category over an algebraically closed field is finite semisimple
spherical. -/
theorem IsSphericalFusion.isFiniteSemisimpleSpherical (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
    [IsSphericalFusion k C] : IsFiniteSemisimpleSpherical k C := by
  let _ := PivotalCategoryB.rigidCategory C
  have hC : IsFusion k C := inferInstance
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  have hs : ∀ a : SimpleClass C, IsSimpleObject k a.out := fun a =>
    (isSimpleObject_iff_simple_of_isSemisimple k a.out).2 inferInstance
  have hinj : ∀ a b : SimpleClass C, Nonempty (a.out ≅ b.out) → a = b := fun _ _ h =>
    SimpleClass.eq_of_nonempty_out_iso h
  have hall : ∀ X : C, IsSimpleObject k X → ∃ a : SimpleClass C, Nonempty (X ≅ a.out) :=
    fun X hX => SimpleClass.exists_nonempty_iso_out X
      ((isSimpleObject_iff_simple_of_isSemisimple k X).1 hX)
  have hsplit : IsSplittingFamily k (fun a : SimpleClass C => a.out) :=
    isSplittingFamily_iff.2 ⟨hs, fun i j hij g => (SimpleClass.homOrthogonal_out hij).elim g 0,
      fun X => (nonempty_decomposition_out k X).elim fun D =>
        ⟨D.n, fun m => ⟨D.idx m, D.π m, D.ι m⟩, D.total⟩⟩
  have hnd : IsNonDegenerate C := fun X Y =>
    ⟨fun f hf => by
      by_contra hne
      obtain ⟨g, hg⟩ := exists_scalarTrace_comp_ne_zero_left k hC f hne
      apply hg
      unfold PivotalCategoryB.scalarTrace
      rw [hf g, endScalar_zero],
    fun g hg => by
      by_contra hne
      obtain ⟨f, hf⟩ := exists_scalarTrace_comp_ne_zero_right k hC g hne
      apply hf
      unfold PivotalCategoryB.scalarTrace
      rw [hg f, endScalar_zero]⟩
  refine ⟨⟨IsAdditiveSpherical.of_isFusion k, hnd, Set.range fun a : SimpleClass C => a.out,
    hsplit.of_complete ?_ ?_ ?_⟩,
    (finite_image_quotient_iff hs hinj hall).2 (SimpleClass.finite_of_isFiniteAbelian k C)⟩
  · rintro ⟨_, a, rfl⟩
    exact hs a
  · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
    exact Subtype.ext (congrArg (fun c : SimpleClass C => c.out) (hinj a b h))
  · intro X hX
    obtain ⟨a, ha⟩ := hall X hX
    exact ⟨⟨a.out, a, rfl⟩, ha⟩

end TensorCat
