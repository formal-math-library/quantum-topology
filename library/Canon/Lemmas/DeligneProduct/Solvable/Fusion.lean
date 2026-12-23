import Canon.Lemmas.DeligneProduct.Rigid
import Canon.Lemmas.TensorCat.DeligneProductPremodular

/-!
# A Deligne product of fusion categories is a fusion category

`TensorCat.IsDeligneProduct.isFusion`, the variant of
`TensorCat.isFusion_of_isDeligneProduct` that asks neither a braiding nor duals of the product.
-/

universe w v u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

section Fusion

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {T : C × D ⥤ E} [T.Monoidal]

/-- D.1. The Deligne product of two fusion categories over an algebraically closed field is a
fusion category (no braiding or duals asked of the product). -/
theorem IsDeligneProduct.isFusion [IsFusion k C] [IsFusion k D]
    (hT : IsDeligneProduct k T) : IsFusion k E := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have oC : HomOrthogonal (fun a : SimpleClass C => a.out) := SimpleClass.homOrthogonal_out
  have oD : HomOrthogonal (fun a : SimpleClass D => a.out) := SimpleClass.homOrthogonal_out
  have sC : ∀ (a : SimpleClass C) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out := fun a f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  have sD : ∀ (a : SimpleClass D) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out := fun a f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  let S : SimpleClass C × SimpleClass D → E := fun p => T.obj (p.1.out, p.2.out)
  have o : HomOrthogonal S := hT.homOrthogonal oC oD
  have hs : ∀ p (f : S p ⟶ S p), ∃ c : k, f = c • 𝟙 (S p) := fun p =>
    hT.exists_eq_smul_id (sC p.1) (sD p.2)
  have hdec : ∀ Z : E, Nonempty (Semisimple.Decomposition S Z) :=
    hT.nonempty_decomposition oC oD sC sD (nonempty_decomposition_out k)
      (nonempty_decomposition_out k)
  have := hT.hasFiniteBiproducts
  have : HasBinaryBiproducts E := hasBinaryBiproducts_of_finite_biproducts E
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  let _ : RigidCategory D := IsMultitensor.rigidCategory k D
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasFiniteBiproducts k D
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have hadd : MonoidalPreadditive E := hT.monoidalPreadditiveB
  have hlin : MonoidalLinear k E := hT.monoidalLinear
  refine SemisimpleAbelian.isFusion_of_split_family k S hs (fun i j hij f => o.eq_zero hij f)
    (fun Z => ?_) hT.nonempty_rigidCategory hadd hlin
    (hT.bijective_algebraMap_end_unit IsTensor.unit_end IsTensor.unit_end)
  obtain ⟨DZ⟩ := hdec Z
  obtain ⟨b, hb, hbil⟩ := DZ.exists_bicone
  exact ⟨DZ.n, DZ.idx, b, hbil, ⟨eqToIso hb.symm⟩⟩

end Fusion

end TensorCat
