/-
The central charge of the category of local modules: proof.
-/
import Canon.FurtherTheorems.LocalModules.Proofs.ChargeLemmas
import Canon.FurtherTheorems.LocalModules.Statements

/-!
# The central charge of the category of local modules: proof

Let `C` be a modular tensor category over an algebraically closed field of characteristic zero and
`A` a connected étale algebra with trivial twist.  The Gauss sum of the category of local modules is
that of `C` divided by the dimension `d(A)`, and its dimension is that of `C` divided by `d(A)²`.
-/

universe w v u

namespace FurtherTheorems.LocalModules

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat FurtherTheorems.Condensation

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- The category of local modules has the central charge of the modular tensor category.

Route: Kirillov and Ostrik show that the forgetful functor, as a map of Grothendieck groups, is
compatible with the S- and T-matrices up to the factor `d(A)`, and read off the central charge. Here
the Gauss sum and the dimension of the category of local modules are computed
(`TensorCat.LocalMod.gaussSum_twistIso`, `TensorCat.LocalMod.premodularDim_twistIso`).  They
determine the central charge, since `d(A)` is positive under every embedding into the complex
numbers (`FurtherTheorems.Condensation.exists_pos_map_ribbonScalarDim`). -/
theorem centralCharge_localMod_proved [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModularTensorCategory k θ) (A : C) [MonObj A] [IsCommMonObj A]
    (hA : IsCondensable k A) (hθA : θ.hom.app A = 𝟙 A) :
    haveI : IsFusion k C := hC.1.1
    haveI := IsMultitensor.hasCoequalizers k C
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft k
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight k
    ∃ θA : 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A),
      (∀ M : LocalMod A, (θA.hom.app M).1 = θ.hom.app M.X) ∧
      Nonempty (RightRigidCategory (LocalMod A)) ∧
      ∀ [RightRigidCategory (LocalMod A)] (φ : k →+* ℂ),
        centralCharge φ θA = centralCharge φ θ := by
  have : IsFusion k C := hC.1.1
  have := IsMultitensor.hasCoequalizers k C
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft k
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight k
  have hM : HasTrivialMugerCenter C := hC.hasTrivialMugerCenter k
  have hL := LocalMod.isFusion_of_isNondegenerate k hM hA
  exact ⟨LocalMod.twistIso (A := A) hC.1.2.1 hθA, fun M => rfl,
    ⟨(IsMultitensor.rigid (k := k) (C := LocalMod A)).some.toRightRigidCategory⟩,
    fun φ => centralCharge_twistIso k φ hC hA hθA⟩

end FurtherTheorems.LocalModules
