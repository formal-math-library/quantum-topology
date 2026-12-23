import Canon.ChainFactorization.CharacterVariety.AzumayaOver
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Charts
import Canon.Lemmas.RingTheory.Azumaya
import Canon.Lemmas.StatementNotions.AzumayaFibre.Localization

/-!
# Azumaya over a set of closed points: the fibres

An algebra that is finite over a subring of its centre is Azumaya over a set of closed points with
algebraically closed residue fields if and only if its fibres there are matrix algebras.

## Main results

* `Algebra.isAzumayaOver_iff_closedPoints`: it is enough to look at the stalks at closed points.
* `Algebra.isAzumayaOver_iff_fibre`: the criterion by the fibres.
-/

noncomputable section

open scoped TensorProduct

namespace Algebra

open FurtherTheory.QuiverAzumaya

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- A finite free Azumaya algebra over a nontrivial ring has positive rank. -/
private theorem nonempty_of_basis {L B κ : Type*} [CommRing L] [Nontrivial L] [Ring B] [Algebra L B]
    (h : IsAzumaya L B) (b : Module.Basis κ L B) : Nonempty κ := by
  by_contra hk
  rw [not_nonempty_iff] at hk
  have := b.repr.toEquiv.subsingleton
  exact one_ne_zero (α := L) (h.toFaithfulSMul.eq_of_smul_eq_smul fun _ => Subsingleton.elim _ _)

/-- Base change in two steps. -/
private def cancelBaseChange (L S A : Type*) [CommRing L] [CommRing S] [Ring A]
    [Algebra R L] [Algebra R S] [Algebra L S] [IsScalarTower R L S] [Algebra R A] :
    S ⊗[L] (L ⊗[R] A) ≃ₐ[S] S ⊗[R] A :=
  AlgEquiv.symm <| AlgEquiv.ofLinearEquiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R L S S A).symm
    (by simp [Algebra.TensorProduct.one_def]) <|
      LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ ↦ by simp)

/-- The Azumaya property of a stalk passes to every algebra over the local ring. -/
private theorem isAzumaya_tensor (L S A : Type*) [CommRing L] [IsLocalRing L] [CommRing S] [Ring A]
    [Algebra R L] [Algebra R S] [Algebra L S] [IsScalarTower R L S] [Algebra R A]
    (h : IsAzumaya L (L ⊗[R] A)) : IsAzumaya S (S ⊗[R] A) := by
  have : Module.Free L (L ⊗[R] A) := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis L (L ⊗[R] A)
  have := nonempty_of_basis h b
  have := isAzumaya_tensor_of_isUnit b S (((isAzumaya_iff_isUnit_det b).1 h).map _)
  exact IsAzumaya.of_AlgEquiv _ _ _ (cancelBaseChange L S A)

/-- It is enough to look at the closed points. -/
theorem isAzumayaOver_iff_closedPoints (U : Set (MaximalSpectrum R)) :
    Algebra.IsAzumayaOver R A U ↔ ∀ x ∈ U,
      IsAzumaya (Localization.AtPrime x.asIdeal) (Localization.AtPrime x.asIdeal ⊗[R] A) := by
  refine ⟨fun h x hx => h x hx x.toPrimeSpectrum le_rfl, fun h x hx p hp => ?_⟩
  let f : Localization.AtPrime x.asIdeal →ₐ[R] Localization.AtPrime p.asIdeal :=
    IsLocalization.liftAlgHom (M := x.asIdeal.primeCompl) (f := Algebra.ofId R _) fun s =>
      IsLocalization.map_units (M := p.asIdeal.primeCompl) _ ⟨s, fun hs => s.2 (hp hs)⟩
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R (Localization.AtPrime x.asIdeal) (Localization.AtPrime p.asIdeal) :=
    IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  exact isAzumaya_tensor (Localization.AtPrime x.asIdeal) _ A (h x hx)

/-- **The fibres are matrix algebras**: for an algebra that is finite over a subring of its centre,
the condition says, at points with algebraically closed residue field, that the fibre at every point
of `U` is a full matrix algebra. -/
theorem isAzumayaOver_iff_fibre [Module.Finite R A] (hinj : Function.Injective (algebraMap R A))
    (U : Set (MaximalSpectrum R)) (hU : ∀ x ∈ U, IsAlgClosed x.asIdeal.ResidueField) :
    Algebra.IsAzumayaOver R A U ↔ ∀ x ∈ U, ∃ (n : ℕ) (_ : NeZero n), Nonempty
      ((R ⧸ x.asIdeal) ⊗[R] A ≃ₐ[R ⧸ x.asIdeal] Matrix (Fin n) (Fin n) (R ⧸ x.asIdeal)) := by
  rw [isAzumayaOver_iff_closedPoints]
  refine forall₂_congr fun x hx => ?_
  have := hU x hx
  simp_rw [Ideal.nonempty_algEquiv_matrix_quotient_iff_residueField]
  refine ⟨IsAzumaya.exists_algEquiv_matrix_residueField_tensorProduct x.asIdeal A,
    fun ⟨n, _, ⟨e⟩⟩ => StatementNotions.isAzumaya_of_algEquiv_matrix
      (Algebra.TensorProduct.includeLeft_injective (S := R) hinj)
      ((IsAzumaya.residueFieldTensorAtPrimeEquiv x.asIdeal A).trans e)⟩

end Algebra
