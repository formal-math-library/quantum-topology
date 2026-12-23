/-
Lifting trivialisations of affine torsors along thickenings.
-/
import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.Lemmas.AffineGroup.Torsor.Trivial
import Mathlib.RingTheory.Smooth.Basic

/-!
# Trivialisations lift along thickenings

A section of a torsor is the same as a trivialisation.  For a smooth group the functions on a
torsor are smooth over the base, so sections, and with them trivialisations, lift along
surjections of bases with nilpotent kernel.

## Main results

* `HopfAlgebra.AffineTorsor.exists_hom_unit_of_section`: the trivialisation of a section.
* `HopfAlgebra.AffineTorsor.exists_lift_trivialisation`: trivialisations lift.
-/

noncomputable section

open RightComodule WithConv

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B₀ : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing B] [Algebra k B] [CommRing B₀] [Algebra k B₀]

/-- A section of a torsor gives the trivialisation whose point carries it to the identity. -/
theorem exists_hom_unit_of_section (U : AffineTorsor k H B) (s : U.A →ₐ[B] B) :
    ∃ φ : Hom (Algebra.ofId k B) (unit k H) U,
      U.isAlgebraCoaction.act (U.baseMap.comp (s.restrictScalars k))
        (homPoint φ : WithConv (H →ₐ[k] U.A)) = AlgHom.id k U.A := by
  set hP := U.isAlgebraCoaction
  set x : U.A →ₐ[k] U.A := U.baseMap.comp (s.restrictScalars k)
  have hx : ∀ b, x (algebraMap B U.A b) = AlgHom.id k U.A (algebraMap B U.A b) := fun b ↦ by
    show algebraMap B U.A (s (algebraMap B U.A b)) = _
    rw [s.commutes]
    rfl
  let γ := U.isTorsor.translation x (AlgHom.id k U.A) hx
  have hγ : hP.act x γ = AlgHom.id k U.A := U.isTorsor.act_translation x _ hx
  let L : U.A →ₐ[k] TensorProduct k U.A H := Algebra.TensorProduct.includeLeft
  have hρx : hP.algHom.comp x = L.comp x := AlgHom.ext fun a ↦
    mem_invariants.mp (U.isTorsor.isInvariantOver _)
  have hcov : toConv (hP.algHom.comp γ.ofConv) =
      toConv (L.comp γ.ofConv) * toConv Algebra.TensorProduct.includeRight := by
    refine (U.isTorsor.existsUnique_act_eq (L.comp x) hP.algHom fun b ↦ ?_).unique ?_ ?_
    · show L (x (algebraMap B U.A b)) = _
      rw [hx]
      exact (mem_invariants.mp (U.isTorsor.isInvariantOver b)).symm
    · rw [← hρx, ← hP.comp_act, hγ, AlgHom.comp_id]
    · rw [← hP.act_act, ← hP.comp_act, hγ, AlgHom.comp_id]
      exact hP.algHom_eq_act.symm
  refine ⟨⟨γ.ofConv, (hP.isEquivariant_self_iff _).2 (Units.ext hcov), fun c ↦ ?_⟩, hγ⟩
  exact (γ.ofConv.commutes c).trans (IsScalarTower.algebraMap_apply k B U.A c)

/-- The trivialisation of a torsor carries its section to the identity. -/
theorem exists_section_of_hom_unit {U : AffineTorsor k H B}
    (φ : Hom (Algebra.ofId k B) (unit k H) U) :
    ∃ s : U.A →ₐ[k] B, (∀ b, s (algebraMap B U.A b) = b) ∧
      U.isAlgebraCoaction.act (U.baseMap.comp s) (homPoint φ : WithConv (H →ₐ[k] U.A)) =
        AlgHom.id k U.A := by
  obtain ⟨s, ⟨hs, hsb⟩, -⟩ := φ.existsUnique_algHom
    ((1 : WithConv (H →ₐ[k] B)).ofConv) (AlgHom.id k B) fun c ↦
      ((1 : WithConv (H →ₐ[k] B)).ofConv.commutes c).trans ((AlgHom.id k B).commutes c).symm
  have hs1 : toConv ((U.baseMap.comp s).comp φ.toAlgHom) = (1 : WithConv (H →ₐ[k] U.A)) := by
    refine WithConv.ofConv_injective (AlgHom.ext fun h ↦ ?_)
    show U.baseMap (s (φ.toAlgHom h)) = _
    rw [show s (φ.toAlgHom h) = (1 : WithConv (H →ₐ[k] B)).ofConv h from DFunLike.congr_fun hs h]
    simp [AlgHom.convOne_apply]
  refine ⟨s, DFunLike.congr_fun hsb, φ.algHom_ext (fun h ↦ ?_) fun b ↦ ?_⟩
  · rw [AlgHom.id_apply, IsAlgebraCoaction.act_apply]
    have h2 : φ.toAlgHom.toLinearMap.rTensor H (Coalgebra.comul h) =
        U.coaction.coact (φ.toAlgHom h) := LinearMap.congr_fun φ.isEquivariant h
    rw [← h2]
    have e : (toConv ((U.baseMap.comp s).comp φ.toAlgHom) *
        (homPoint φ : WithConv (H →ₐ[k] U.A))).ofConv h = φ.toAlgHom h := by
      rw [hs1, one_mul]
      rfl
    refine Eq.trans ?_ e
    rw [AlgHom.convMul_apply]
    induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul a c => simp
  · rw [IsAlgebraCoaction.act_algebraMap _ U.isTorsor.isInvariantOver]
    exact congrArg (algebraMap B U.A) (DFunLike.congr_fun hsb b)

/-- Under a smooth group a trivialisation of the reduction of a torsor along a surjection with
nilpotent kernel lifts. -/
theorem exists_lift_trivialisation [Algebra.Smooth k H] {π : B →ₐ[k] B₀}
    (hπ : Function.Surjective π) (hker : IsNilpotent (RingHom.ker π.toRingHom))
    {U : AffineTorsor k H B} {U₀ : AffineTorsor k H B₀} (r : Hom π U U₀)
    (φ₀ : Hom (Algebra.ofId k B₀) (unit k H) U₀) :
    ∃ φ : Hom (Algebra.ofId k B) (unit k H) U, r.toAlgHom.comp φ.toAlgHom = φ₀.toAlgHom := by
  obtain ⟨s₀, hs₀, hact₀⟩ := exists_section_of_hom_unit φ₀
  let _ : Algebra B B₀ := π.toRingHom.toAlgebra
  let π' : B →ₐ[B] B₀ := Algebra.ofId B B₀
  let t₀ : U.A →ₐ[B] B₀ :=
    { (s₀.comp r.toAlgHom).toRingHom with
      commutes' := fun b ↦ (congrArg s₀ (r.map_algebraMap b)).trans (hs₀ _) }
  have := U.isTorsor.smooth
  have hker' : IsNilpotent (RingHom.ker π'.toRingHom) := hker
  let s : U.A →ₐ[B] B := Algebra.FormallySmooth.liftOfSurjective t₀ π' hπ hker'
  have hs : ∀ a, π (s a) = s₀ (r.toAlgHom a) := fun a ↦
    DFunLike.congr_fun (Algebra.FormallySmooth.comp_liftOfSurjective t₀ π' hπ hker') a
  obtain ⟨φ, hφ⟩ := exists_hom_unit_of_section U s
  refine ⟨φ, ?_⟩
  let x : U.A →ₐ[k] U₀.A := (U₀.baseMap.comp s₀).comp r.toAlgHom
  have hrx : r.toAlgHom.comp (U.baseMap.comp (s.restrictScalars k)) = x := AlgHom.ext fun a ↦
    (r.map_algebraMap (s a)).trans (congrArg (algebraMap B₀ U₀.A) (hs a))
  have h₁ : U.isAlgebraCoaction.act x (toConv (r.toAlgHom.comp φ.toAlgHom)) = r.toAlgHom := by
    have h := U.isAlgebraCoaction.comp_act r.toAlgHom (U.baseMap.comp (s.restrictScalars k))
      (homPoint φ : WithConv (H →ₐ[k] U.A))
    rw [hφ, AlgHom.comp_id, hrx] at h
    exact h.symm
  have h₂ : U.isAlgebraCoaction.act x (homPoint φ₀ : WithConv (H →ₐ[k] U₀.A)) = r.toAlgHom := by
    rw [← U.isAlgebraCoaction.act_comp_of_isEquivariant U₀.isAlgebraCoaction r.isEquivariant,
      hact₀, AlgHom.id_comp]
  refine congrArg WithConv.ofConv ((U.isTorsor.existsUnique_act_eq x r.toAlgHom fun b ↦ ?_).unique
    h₁ h₂)
  show algebraMap B₀ U₀.A (s₀ (r.toAlgHom (algebraMap B U.A b))) = _
  rw [r.map_algebraMap, hs₀]

end HopfAlgebra.AffineTorsor
