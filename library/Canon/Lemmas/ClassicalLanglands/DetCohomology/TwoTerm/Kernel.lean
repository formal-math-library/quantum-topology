import Canon.Lemmas.RingTheory.BaseChangeMap
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Line
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Resolutions from kernels of surjections

If a finite free module added in degree `0` makes a two-term complex surjective and the kernel of
the surjection becomes free after a change of ring, the free module and that kernel form a
resolution of the changed complex. For a finite projective kernel this happens near every prime.

## Main statements

* `DetCohomology.nonempty_res_of_free`.
* `DetCohomology.exists_nonempty_res_nhds`.
-/

open Matrix
open scoped TensorProduct

namespace DetCohomology

universe u

variable {R : Type u} [CommRing R] {M₀ M₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁]
  [Module R M₀] [Module R M₁] {d : M₀ →ₗ[R] M₁}

/-- A surjection whose kernel is free after a change of ring gives a resolution there. -/
theorem nonempty_res_of_free {S : Type u} [CommRing S] [Algebra R S] {N₀ N₁ : Type u}
    [AddCommGroup N₀] [AddCommGroup N₁] [Module R N₀] [Module R N₁] [Module S N₀] [Module S N₁]
    [IsScalarTower R S N₀] [IsScalarTower R S N₁] {d' : N₀ →ₗ[S] N₁} {j₀ : M₀ →ₗ[R] N₀}
    {j₁ : M₁ →ₗ[R] N₁} (hj : ∀ m, d' (j₀ m) = j₁ (d m)) (h₀ : IsBaseChange S j₀)
    (h₁ : IsBaseChange S j₁) [Module.Projective R M₁] {n : ℕ} (ψ : (Fin n → R) →ₗ[R] M₁)
    (hψ : Function.Surjective (d.coprod ψ))
    [Module.Free S (S ⊗[R] LinearMap.ker (d.coprod ψ))]
    [Module.Finite S (S ⊗[R] LinearMap.ker (d.coprod ψ))] : Nonempty (Res d') := by
  let D := d.coprod ψ
  let P := LinearMap.ker D
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property D LinearMap.id hψ
  have hσ' : ∀ m, D (σ m) = m := LinearMap.congr_fun hσ
  let π : M₀ × (Fin n → R) →ₗ[R] P := (LinearMap.id - σ.comp D).codRestrict P fun x => by
    simp only [P, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, map_sub, hσ', sub_self]
  let E : (Fin n → R) →ₗ[R] Fin n → S := (Algebra.linearMap R S).compLeft (Fin n)
  have hE : IsBaseChange S E := IsBaseChange.finitePow _ (IsBaseChange.linearMap R S)
  let u := j₀.prodMap E
  have hu : IsBaseChange S u := IsBaseChange.prodMap _ _ h₀ hE
  let ψ' : (Fin n → S) →ₗ[S] N₁ := hE.lift (j₁.comp ψ)
  have hψ' : ∀ y, ψ' (E y) = j₁ (ψ y) := hE.lift_eq _
  let D' := d'.coprod ψ'
  have hD : ∀ x, D' (u x) = j₁ (D x) := fun x => by
    simp [D', u, D, hj, hψ']
  let σ' : N₁ →ₗ[S] N₀ × (Fin n → S) := h₁.lift (u.comp σ)
  have hσ₁ : ∀ m, σ' (j₁ m) = u (σ m) := h₁.lift_eq _
  have hD' : D'.comp σ' = LinearMap.id := h₁.algHom_ext _ _ fun m => by
    simp [hσ₁, hD, hσ']
  let hP : IsBaseChange S (TensorProduct.mk R S P 1) := TensorProduct.isBaseChange R P S
  let w : S ⊗[R] P →ₗ[S] N₀ × (Fin n → S) := hP.lift (u.comp P.subtype)
  have hw : ∀ p : P, w (1 ⊗ₜ p) = u p.1 := hP.lift_eq _
  let r : N₀ × (Fin n → S) →ₗ[S] S ⊗[R] P := hu.lift ((TensorProduct.mk R S P 1).comp π)
  have hr : ∀ x, r (u x) = 1 ⊗ₜ π x := hu.lift_eq _
  have hrw : r.comp w = LinearMap.id := hP.algHom_ext _ _ fun p => by
    have e : π p.1 = p := Subtype.ext (by simp [π, show D p.1 = 0 from p.2])
    simp [hw, hr, e]
  have hwr : w.comp r = LinearMap.id - σ'.comp D' := hu.algHom_ext _ _ fun x => by
    simp [hr, hw, hD, hσ₁, π, map_sub]
  have hker : ∀ p, D' (w p) = 0 := LinearMap.congr_fun (g := 0)
    (hP.algHom_ext (D'.comp w) 0 fun p => by simp [hw, hD, show D p.1 = 0 from p.2])
  let β := Module.Free.chooseBasis S (S ⊗[R] P)
  let b := β.reindex (Fintype.equivFin _)
  let K := w.comp b.equivFun.symm.toLinearMap
  have hK : ∀ z, D' z = 0 → ∃ x, K x = z := fun z hz => ⟨b.equivFun (r z), by
    simpa [K, hz] using LinearMap.congr_fun hwr z⟩
  have hK' : Function.Injective K := fun x y h => b.equivFun.symm.injective (by
    simpa [K] using (LinearMap.congr_fun hrw (b.equivFun.symm x)).symm.trans
      ((congrArg r h).trans (LinearMap.congr_fun hrw (b.equivFun.symm y))))
  let A := LinearMap.toMatrix' (-(LinearMap.snd S N₀ (Fin n → S)).comp K)
  have hA : ∀ x, A *ᵥ x = -(K x).2 := fun x => by simp [A, neg_mulVec]
  have hcomm : ∀ x, d' (K x).1 = ψ' (A *ᵥ x) := fun x => by
    rw [hA, map_neg, eq_neg_iff_add_eq_zero]
    have h : D' (K x) = 0 := hker (b.equivFun.symm x)
    rwa [LinearMap.coprod_apply] at h
  refine ⟨⟨⟨⟨_, n, A⟩, (LinearMap.fst S N₀ (Fin n → S)).comp K, ψ', hcomm⟩,
    fun x hx hx' => hK' ?_, fun m hm => ?_, fun y m hy => ?_, fun m => ?_⟩⟩
  · change (K x).1 = 0 at hx'
    rw [hA, neg_eq_zero] at hx
    rw [map_zero]
    exact Prod.ext hx' hx
  · obtain ⟨x, hx⟩ := hK (m, 0) (by simp [D', hm])
    exact ⟨x, by rw [hA, hx, neg_zero], show (K x).1 = m by rw [hx]⟩
  · change ψ' y = d' m at hy
    obtain ⟨x, hx⟩ := hK (m, -y) (by simp [D', hy])
    exact ⟨x, by rw [hA, hx, neg_neg]⟩
  · refine ⟨(σ' m).2, (σ' m).1, ?_⟩
    rw [add_comm]
    exact (LinearMap.congr_fun hD' m).symm

/-- A module that becomes free on inverting `g` is free over every ring inverting `g`. -/
theorem free_tensor_of_isLocalization (P : Type u) [AddCommGroup P] [Module R P] (g : R)
    (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away g S]
    [Module.Free (Localization (.powers g)) (LocalizedModule (.powers g) P)] :
    Module.Free S (S ⊗[R] P) := by
  have : Module.Free (Localization (.powers g)) (Localization (.powers g) ⊗[R] P) :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct (.powers g) P)
  let e : Localization (.powers g) →ₐ[R] S :=
    (IsLocalization.algEquiv (.powers g) (Localization (.powers g)) S).toAlgHom
  let := e.toRingHom.toAlgebra
  have : IsScalarTower R (Localization (.powers g)) S :=
    IsScalarTower.of_algebraMap_eq fun r => (e.commutes r).symm
  exact Module.Free.of_equiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R (Localization (.powers g)) S S P)

/-- Near every prime, a surjection with finite projective kernel gives resolutions of all changes
of ring that invert a function not in the prime. -/
theorem exists_nonempty_res_nhds [Module.Projective R M₁] {n : ℕ} (ψ : (Fin n → R) →ₗ[R] M₁)
    (hψ : Function.Surjective (d.coprod ψ)) [Module.Finite R (LinearMap.ker (d.coprod ψ))]
    [Module.Projective R (LinearMap.ker (d.coprod ψ))] (p : PrimeSpectrum R) :
    ∃ g ∉ p.asIdeal, ∀ (S : Type u) [CommRing S] [Algebra R S], IsLocalization.Away g S →
      ∀ (N₀ N₁ : Type u) [AddCommGroup N₀] [AddCommGroup N₁] [Module S N₀] [Module S N₁]
        (d' : N₀ →ₗ[S] N₁) (u₀ : M₀ →+ N₀) (u₁ : M₁ →+ N₁),
        (algebraMap R S).IsBaseChangeMap u₀ → (algebraMap R S).IsBaseChangeMap u₁ →
        (∀ m, d' (u₀ m) = u₁ (d m)) → Nonempty (Res d') := by
  let P := LinearMap.ker (d.coprod ψ)
  have hp : p ∈ Module.freeLocus R P := by
    rw [Module.freeLocus_eq_univ]
    exact Set.mem_univ p
  have : Module.FinitePresentation R P := Module.finitePresentation_of_projective R P
  have : Module.Free _ _ := hp
  obtain ⟨g, hg, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    (M := P) (M' := LocalizedModule p.asIdeal.primeCompl P)
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl P)
    (Localization.AtPrime p.asIdeal)
  refine ⟨g, hg, fun S _ _ (_ : IsLocalization.Away g S) N₀ N₁ _ _ _ _ d' u₀ u₁ h₀ h₁ hj => ?_⟩
  have : Module.Free S (S ⊗[R] P) := free_tensor_of_isLocalization P g S
  let : Module R N₀ := Module.compHom N₀ (algebraMap R S)
  let : Module R N₁ := Module.compHom N₁ (algebraMap R S)
  have : IsScalarTower R S N₀ := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R S N₁ := .of_algebraMap_smul fun _ _ => rfl
  let j₀ : M₀ →ₗ[R] N₀ := { toFun := u₀, map_add' := map_add u₀, map_smul' := h₀.map_smul }
  let j₁ : M₁ →ₗ[R] N₁ := { toFun := u₁, map_add' := map_add u₁, map_smul' := h₁.map_smul }
  exact nonempty_res_of_free (j₀ := j₀) (j₁ := j₁) hj (h₀.isBaseChange rfl j₀ fun _ => rfl)
    (h₁.isBaseChange rfl j₁ fun _ => rfl) ψ hψ

end DetCohomology
