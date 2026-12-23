/-
A first-red inflation from a map onto the quotient by the ideal.
-/
import Canon.FoamCategories.Webster.Proofs.FirstRed.Flip
import Canon.FoamCategories.Webster.Proofs.FirstRed.Strata
import Canon.FoamCategories.Webster.Proofs.FirstRed.StratumTor
import Canon.Lemmas.FloerLinks.Webster.MinusculeRings

/-!
# The first-red inflations

A map of `T^λ` onto the algebra of the labels after the first, with kernel the first-red ideal,
has no higher `Tor` of its target with itself and finite projective dimensions, as the ideal is
one of the chain of a standard stratification fixed by the flip.

## Main statements

* `FloerLinks.Webster.isFirstRedInflation_of_kernel`: the homological properties.
-/

noncomputable section

universe u v

open MulOpposite CategoryTheory

namespace FloerLinks.Webster

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (ofStendhal)
open scoped Classical

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  {ℓ : ℕ} {lam : Fin (ℓ + 2) → I → ℕ} {ν : I →₀ ℕ}

/-- A map onto with kernel the first-red ideal, moving the diagrams one place, is an inflation. -/
theorem isFirstRedInflation_of_kernel
    (π : TensorProductAlgebra P lam ν →ₐ[k] TensorProductAlgebra P (lam ∘ Fin.succ) ν)
    (hsurj : Function.Surjective π) (hker : ∀ y, π y = 0 ↔ y ∈ firstRedIdeal P lam ν)
    (he : ∀ (w : Triple ν (ℓ + 2)) (w' : Triple ν (ℓ + 1)), w.1 = none :: w'.1 →
      π (TensorProductAlgebra.e P lam w) = TensorProductAlgebra.e P (lam ∘ Fin.succ) w')
    (hx : ∀ a, π (ofStendhal P lam ν (StendhalAlgebra.x P lam ν (a + 1))) =
      ofStendhal P (lam ∘ Fin.succ) ν (StendhalAlgebra.x P (lam ∘ Fin.succ) ν a))
    (ht : ∀ a, π (ofStendhal P lam ν (StendhalAlgebra.tau P lam ν (a + 1))) =
      ofStendhal P (lam ∘ Fin.succ) ν (StendhalAlgebra.tau P (lam ∘ Fin.succ) ν a)) :
    IsFirstRedInflation π := by
  obtain ⟨S, i, hi, hidem⟩ := exists_stratification_firstRedIdeal P lam ν
  obtain ⟨ψ, hψ, hψψ⟩ := exists_flip P lam ν
  have hker' : ∀ y, π y = 0 ↔ y ∈ S.ideal i := fun y => by rw [hker, hi]
  let _ := Module.compHom (TensorProductAlgebra P (lam ∘ Fin.succ) ν) π.toRingHom
  let _ := Module.compHom (TensorProductAlgebra P (lam ∘ Fin.succ) ν) π.toRingHom.op
  let q : TensorProductAlgebra P lam ν →ₗ[TensorProductAlgebra P lam ν]
      TensorProductAlgebra P (lam ∘ Fin.succ) ν :=
    { toFun := π, map_add' := map_add π, map_smul' := fun r a => map_mul π r a }
  have hq : LinearMap.ker q = S.ideal i :=
    Submodule.ext fun y => LinearMap.mem_ker.trans (hker' y)
  let e : (TensorProductAlgebra P lam ν ⧸ S.ideal i) ≃ₗ[TensorProductAlgebra P lam ν]
      TensorProductAlgebra P (lam ∘ Fin.succ) ν :=
    (Submodule.quotEquivOfEq _ _ hq.symm).trans (q.quotKerEquivOfSurjective hsurj)
  have hpd := hasProjectiveDimensionLT_quotient_ideal S i i.2.le
  -- the flip keeps the ideal
  have hflip : ∀ a ∈ S.ideal i, (ψ a).unop ∈ S.ideal i := by
    intro a ha
    have ha' := TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.1
      (TwoSidedIdeal.mem_asIdeal.1 ha)
    clear ha
    induction ha' using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨_, ⟨x, -, _, ⟨j, hj, rfl⟩, rfl⟩, y, -, rfl⟩ := hz
      have hj' : (ψ (S.idem j)).unop = S.idem j := by
        obtain ⟨F, hF⟩ := hidem j
        rw [hF, map_sum, Finset.unop_sum]
        exact Finset.sum_congr rfl fun w _ => by rw [hψ, unop_op]
      rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, hj']
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
        (TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span ⟨j, hj, rfl⟩)))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, MulOpposite.unop_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg, MulOpposite.unop_neg]; exact neg_mem hx
  let f : (TensorProductAlgebra P lam ν ⧸ S.ideal i) → TensorProductAlgebra P (lam ∘ Fin.succ) ν :=
    Quotient.lift (fun a => π (ψ a).unop) fun a b hab => by
      have hab' : a - b ∈ S.ideal i := (Submodule.quotientRel_def _).1 hab
      rw [← sub_eq_zero, ← map_sub, ← MulOpposite.unop_sub, ← map_sub, hker']
      exact hflip _ hab'
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => ?_, fun z => ?_⟩
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h1 : π (ψ (a - b)).unop = 0 := by
        rw [map_sub, MulOpposite.unop_sub, map_sub, sub_eq_zero]
        exact h
      have h2 := hflip _ ((hker' _).1 h1)
      rw [hψψ] at h2
      exact Ideal.Quotient.eq.2 h2
    · obtain ⟨y, rfl⟩ := hsurj z
      exact ⟨Ideal.Quotient.mk _ (ψ y).unop, congrArg π (hψψ y)⟩
  have : RingHomInvPair (RingHomClass.toRingHom ψ) (RingHomClass.toRingHom ψ.symm) :=
    RingHomInvPair.of_ringEquiv ψ
  have : RingHomInvPair (RingHomClass.toRingHom ψ.symm) (RingHomClass.toRingHom ψ) :=
    RingHomInvPair.of_ringEquiv ψ.symm
  let e' : (TensorProductAlgebra P lam ν ⧸ S.ideal i) ≃ₛₗ[RingHomClass.toRingHom ψ]
      TensorProductAlgebra P (lam ∘ Fin.succ) ν :=
    { Equiv.ofBijective f hf with
      map_add' := fun x y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        show π (ψ (a + b)).unop = π (ψ a).unop + π (ψ b).unop
        rw [map_add, MulOpposite.unop_add, map_add]
      map_smul' := fun r x => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        show π (ψ (r * a)).unop = π (ψ a).unop * π (ψ r).unop
        rw [map_mul, MulOpposite.unop_mul, map_mul] }
  refine ⟨hsurj, hker, he, hx, ht, fun n => ?_, ⟨i + 1, ?_⟩, ⟨i + 1, ?_⟩⟩
  · exact (isTorAcyclic_quotient_ideal S i i.2.le (TensorProductAlgebra P (lam ∘ Fin.succ) ν)
      (fun a ha m => by
        show m * π a = 0
        rw [(hker' a).2 ha, mul_zero]) n).congr_right e
  · exact hasProjectiveDimensionLT_of_retract e.symm.toLinearMap e.toLinearMap
      e.apply_symm_apply _ hpd
  · exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv
      (M := ModuleCat.of (TensorProductAlgebra P lam ν) (TensorProductAlgebra P lam ν ⧸ S.ideal i))
      (N := ModuleCat.of (TensorProductAlgebra P lam ν)ᵐᵒᵖ
        (TensorProductAlgebra P (lam ∘ Fin.succ) ν)) ψ e' i

end FloerLinks.Webster

end
