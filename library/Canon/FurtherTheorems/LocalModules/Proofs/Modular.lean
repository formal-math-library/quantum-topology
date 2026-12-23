import Canon.FurtherTheorems.LocalModules.Proofs.NormalisedMatrices
import Canon.FurtherTheorems.LocalModules.Proofs.SquareCriterion
import Canon.FurtherTheorems.LocalModules.Statements

/-!
# The modular tensor category of local modules

The proof of `FurtherTheorems.LocalModules.isModularTensorCategory_localMod`.
-/

universe w v₁ u₁ v u

namespace FurtherTheorems.LocalModules

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- Local modules over a connected étale algebra with trivial twist are a modular tensor category,
the maps between the Grothendieck rings respect the modular data, and a pre-modular category is
modular exactly when the square of its S-matrix sends the class of the unit object to a non-zero
multiple of itself.

Route: that the twist restricts to local modules and is a ribbon structure there is Theorem 1.17 of
Kirillov and Ostrik, here `TensorCat.LocalMod.twistIso` and `TensorCat.LocalMod.isRibbon_twistIso`;
duals and semisimplicity, their Theorems 1.15 and 3.3, are in
`TensorCat.LocalMod.isFusion_of_isNondegenerate`. Their Lemma 4.6, the last part of the statement,
is `FurtherTheorems.LocalModules.isModularTensorCategory_iff_sq_sMatrix`. Departure in its proof: in
place of the product formula for the S-matrix that they cite from Bakalov and Kirillov it uses
Müger's formula for `S² [𝟙]`, which vanishes outside the Müger centre
(`TensorCat.IsPremodular.sum_ribbonScalarDim_mul_sMatrix_eq`), and Müger's criterion.
Departure for modularity: `S² [𝟙]` is not carried from `C` to the local modules by their
Theorem 4.1; as in the work of Davydov, Müger, Nikshych and Ostrik, local modules have trivial Müger
centre (`TensorCat.LocalMod.hasTrivialMugerCenter`), which makes them modular
(`TensorCat.LocalMod.isModularTensorCategory_twistIso`).
That the two maps commute with the normalised matrices is Theorem 4.1, as in their work
(`FurtherTheorems.Condensation.normalised_twistIso`, from
`FurtherTheorems.Condensation.dualSMatrix_mul_eq` and `FurtherTheorems.Condensation.mul_dualSMatrix_eq`).
Departure in its proof: they compare the double braidings of `V` and of `V ⊗ A` with a local module
by graphs; `FurtherTheorems.Condensation.endScalar_sPairing_forget` compares them by the trace of the
twist, to which simple modules that are not local contribute nothing. -/
theorem isModularTensorCategory_localMod_proved [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModularTensorCategory k θ) (A : C) [MonObj A] [IsCommMonObj A]
    (hA : IsCondensable k A) (hθA : θ.hom.app A = 𝟙 A) :
    haveI : IsFusion k C := hC.1.1
    haveI := IsMultitensor.hasCoequalizers k C
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft k
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight k
    (∃ θA : 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A),
      (∀ M : LocalMod A, (θA.hom.app M).1 = θ.hom.app M.X) ∧
      Nonempty (RightRigidCategory (LocalMod A)) ∧
      ∀ [RightRigidCategory (LocalMod A)], IsModularTensorCategory k θA ∧
        ∀ [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
          [Fintype (SimpleClass (LocalMod A))] [DecidableEq (SimpleClass (LocalMod A))] (D ζ : k),
          let s := D⁻¹ • dualSMatrix k θ
          let t := ζ⁻¹ • twistMatrix k θ
          let sA := (D / ribbonScalarDim k θ A)⁻¹ • dualSMatrix k θA
          let tA := ζ⁻¹ • twistMatrix k θA
          let G : Matrix (SimpleClass C) (SimpleClass (LocalMod A)) k :=
            .of fun V M => (Module.finrank k (V.out ⟶ M.out.X) : k)
          let F : Matrix (SimpleClass (LocalMod A)) (SimpleClass C) k :=
            .of fun M V => (Module.finrank k
              ((⟨M.out.X, M.out.act, M.out.act_one, M.out.act_mul⟩ : RightMod A) ⟶
                ⟨V.out ⊗ A, (α_ V.out A A).hom ≫ V.out ◁ μ[A], LocalMod.free_act_one A V.out,
                  LocalMod.free_act_mul A V.out⟩) : k)
          (s * t) ^ 3 = s ^ 2 → s ^ 4 = 1 →
            ((sA * tA) ^ 3 = sA ^ 2 ∧ sA ^ 4 = 1) ∧
              s * G = G * sA ∧ t * G = G * tA ∧ F * s = sA * F ∧ F * t = tA * F) ∧
    ∀ {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
      [BraidedCategory E] [RightRigidCategory E] [Fintype (SimpleClass E)]
      [DecidableEq (SimpleClass E)] (ϑ : 𝟭 E ≅ 𝟭 E) (hE : IsPremodular k ϑ),
      haveI : IsFusion k E := hE.1
      (IsModularTensorCategory k ϑ ↔ ∃ c : k, c ≠ 0 ∧
        (dualSMatrix k ϑ ^ 2).mulVec (Pi.single (SimpleClass.unit k E) 1) =
          c • Pi.single (SimpleClass.unit k E) 1) := by
  have : IsFusion k C := hC.1.1
  have := IsMultitensor.hasCoequalizers k C
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft k
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight k
  have hM : HasTrivialMugerCenter C := hC.hasTrivialMugerCenter k
  have hθ : IsRibbon θ := hC.1.2
  have hL : IsFusion k (LocalMod A) := LocalMod.isFusion_of_isNondegenerate k hM hA
  obtain ⟨hR⟩ := IsMultitensor.rigid (k := k) (C := LocalMod A)
  refine ⟨⟨LocalMod.twistIso hθ.1 hθA, LocalMod.twistIso_app_val hθ.1 hθA,
    ⟨hR.toRightRigidCategory⟩, ?_⟩, ?_⟩
  · intro _
    refine ⟨LocalMod.isModularTensorCategory_twistIso k hM hA hθ hθA, ?_⟩
    intro _ _ _ _ D ζ s t sA tA G F h3 h4
    exact Condensation.normalised_twistIso k hC hA hθA (fun _ _ => rfl) (fun _ _ => rfl) h3 h4
  · intro E _ _ _ _ _ _ _ _ ϑ hE
    have : IsFusion k E := hE.1
    have h : dualSMatrix k ϑ ^ 2 = sMatrix k ϑ ^ 2 := by
      rw [sq, sq]
      nth_rw 1 [hE.2.dualSMatrix_eq_mul_dualMatrix k]
      rw [dualSMatrix_eq_dualMatrix_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (sMatrix k ϑ),
        ModularData.dualMatrix_mul_self (SimpleClass.dual_involutive k), Matrix.one_mul]
    rw [h]
    exact isModularTensorCategory_iff_sq_sMatrix k hE

end FurtherTheorems.LocalModules
