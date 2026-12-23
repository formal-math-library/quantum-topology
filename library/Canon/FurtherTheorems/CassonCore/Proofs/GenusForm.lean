/-
The form of the closed surface and Meyer's signature.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.TorelliTensor
import Canon.Lemmas.Surface.StandardSmooth
import Canon.FurtherTheorems.CassonCore.Proofs.FormPullback
import Canon.FurtherTheorems.CassonCore.Proofs.InnerVanishing
import Canon.FurtherTheorems.CassonCore.Proofs.SignatureBridge
import Canon.Surface.MeyerCocycle.Proofs.Class

/-!
# The form of the closed surface is cohomologous to a multiple of Meyer's signature

In genus three or more the second cohomology of the mapping class group of a closed surface is
infinite cyclic and Meyer's class is not zero in it.  The form of the closed surface on the tensors
of the automorphisms descends to a cocycle of that group, so it is a rational multiple of Meyer's
signature up to the coboundary of a function on the group.

## Main results

* `FurtherTheorems.CassonCore.exists_genusForm_eq`: this function in the word model.
-/

open Matrix Function
open CategoryTheory hiding Aut
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.CassonCore

open Surface.Johnson (wordStabilizer)
open FiniteTypeFoundations.MoritaCore
open FiniteTypeFoundations.JohnsonKernel (Realises act_one tensor_one)

variable {g : ℕ}

/-- If the second cohomology is cyclic and `τ` has four times the class of a generator, up to sign,
then four times each cocycle is cohomologous to a multiple of `τ`. -/
theorem exists_eq_add_coboundary {G : Type} [Group G] {τ : G × G → ℤ}
    (hτ : τ ∈ groupCohomology.cocycles₂ (Rep.trivial ℤ G ℤ))
    {u : groupCohomology.H2 (Rep.trivial ℤ G ℤ)} (hu : ∀ y, ∃ n : ℤ, y = n • u)
    (hτu : groupCohomology.H2π _ ⟨τ, hτ⟩ = (4 : ℤ) • u ∨
      groupCohomology.H2π _ ⟨τ, hτ⟩ = -((4 : ℤ) • u))
    {c : G → G → ℤ} (hc : ∀ x y z, c y z + c x (y * z) = c (x * y) z + c x y) :
    ∃ (N : ℤ) (F : G → ℤ), ∀ a b, 4 * c a b = N * τ (a, b) + (F a + F b - F (a * b)) := by
  let x : groupCohomology.cocycles₂ (Rep.trivial ℤ G ℤ) := ⟨fun p => c p.1 p.2, by
    rw [groupCohomology.mem_cocycles₂_iff]
    exact fun a b d => (hc a b d).symm⟩
  let y : groupCohomology.cocycles₂ (Rep.trivial ℤ G ℤ) := ⟨τ, hτ⟩
  obtain ⟨k, hk⟩ := hu (groupCohomology.H2π _ x)
  obtain ⟨N, hN⟩ : ∃ N : ℤ,
      groupCohomology.H2π (Rep.trivial ℤ G ℤ) ((4 : ℤ) • x - N • y) = 0 := by
    rcases hτu with h | h
    · exact ⟨k, by rw [map_sub, map_zsmul, map_zsmul, hk, h, smul_comm, sub_self]⟩
    · exact ⟨-k, by rw [map_sub, map_zsmul, map_zsmul, hk, h, neg_zsmul, zsmul_neg, neg_neg,
        smul_comm, sub_self]⟩
  obtain ⟨F, hF⟩ := (groupCohomology.H2π_eq_zero_iff _).1 hN
  refine ⟨N, F, fun a b => ?_⟩
  have h : F b - F (a * b) + F a = 4 * c a b - N * τ (a, b) :=
    (show _ = ((4 : ℤ) • x - N • y) (a, b) by simpa using congrFun hF (a, b))
  linarith

/-- The surviving parts of the tensors of the automorphisms form a crossed homomorphism. -/
theorem alternate_primitive_mul (α β : wordStabilizer g) :
    alternate (primitive (tensor ((α * β : wordStabilizer g) : Aut g))) =
      alternate (primitive (tensor (α : Aut g))) +
        act (classMatrix (α : Aut g)) (alternate (primitive (tensor (β : Aut g)))) := by
  rw [tensor_mul, primitive_add, map_add, primitive_act, alternate_act]

/-- Nothing survives of an automorphism that is inner on the closed surface. -/
theorem alternate_primitive_of_realises {κ : wordStabilizer g} {w : FreeGroup (Fin g ⊕ Fin g)}
    (hκ : Realises κ w) : alternate (primitive (tensor (κ : Aut g))) = 0 :=
  (exists_alternate_tensor_eq_outer _ _ (realises_inv hκ)).elim fun _ =>
    alternate_primitive_eq_zero

/-- **The form of the closed surface is cohomologous to a multiple of Meyer's signature** on the
closed surface. -/
theorem exists_genusForm_eq (hg : 3 ≤ g) : ∃ (r : ℚ) (f : wordStabilizer g → ℚ),
    (∀ α β : wordStabilizer g, f α + f β - f (α * β) =
      genusForm (tensor (α : Aut g)⁻¹) (tensor (β : Aut g)) + r * sigma α β) ∧
    f (relatorConj g) = 0 := by
  classical
  let Sg : Surface.ClosedOriented (Surface.standard g) g :=
    ⟨Surface.standardOrientation g, Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)⟩
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.connectedSpace
  obtain ⟨η, Φ, hη, -, hΦ, hind, hker, -⟩ := exists_marking Sg.orientation (by omega) Sg.isOfType
    (Classical.arbitrary _)
  obtain ⟨b, hb⟩ := Sg.exists_isSymplecticBasis
  have := Sg.isOfType.pathConnectedSpace
  obtain ⟨c, -, hc, -⟩ := exists_homologySignature_eq (by omega) hη hind hb
  obtain ⟨hm, u, hu, -, hτ⟩ := Sg.exists_generator_meyerCocycle hg hb
  have hbij := Sg.bijective_toHomeoMod (by omega)
  let Ψ := (Surface.Mod.toHomeoMod Sg.orientation ∅).comp Φ
  have hΨ : Surjective Ψ := hbij.2.comp hΦ
  have hΨker : ∀ α, Ψ α = 1 ↔ ∃ w, Realises α w := fun α =>
    (map_eq_one_iff _ hbij.1).trans (hker α)
  -- the surviving parts descend
  let U : wordStabilizer g → Tens g := fun α => alternate (primitive (tensor (α : Aut g)))
  have hU : ∀ α α', Ψ α = Ψ α' → U α = U α' := fun α α' h => by
    obtain ⟨w, hw⟩ := (hΨker (α⁻¹ * α')).1 (by rw [map_mul, map_inv, h, inv_mul_cancel])
    have h := alternate_primitive_mul α (α⁻¹ * α')
    rw [mul_inv_cancel_left, alternate_primitive_of_realises hw, map_zero, add_zero] at h
    exact h.symm
  let ρ : wordStabilizer g →* Module.End ℤ (Tens g) :=
    { toFun := fun α => act (classMatrix (α : Aut g))
      map_one' := LinearMap.ext fun T => by
        rw [Subgroup.coe_one, classMatrix_one, act_one, Module.End.one_apply]
      map_mul' := fun α β => LinearMap.ext fun T => by
        rw [Module.End.mul_apply, act_act, ← classMatrix_mul, Subgroup.coe_mul] }
  have hco := crossed_pairing_cocycle ρ tripleForm (fun α => tripleForm_act (omega_mulVec α)) U
    alternate_primitive_mul
  let s := surjInv hΨ
  have hs : ∀ a, Ψ (s a) = a := surjInv_eq hΨ
  let cc : Surface.HomeoMod Sg.orientation (∅ : Set (Surface.standard g)) →
      Surface.HomeoMod Sg.orientation (∅ : Set (Surface.standard g)) → ℤ :=
    fun a b => tripleForm (U (s a)⁻¹) (U (s b))
  have hcc : ∀ α β, cc (Ψ α) (Ψ β) = tripleForm (U α⁻¹) (U β) := fun α β => by
    simp only [cc]
    rw [hU (s (Ψ α))⁻¹ α⁻¹ (by rw [map_inv, map_inv, hs]), hU (s (Ψ β)) β (hs _)]
  obtain ⟨N, F, hF⟩ := exists_eq_add_coboundary hm hu hτ (c := cc) fun x y z => by
    obtain ⟨α, rfl⟩ := hΨ x
    obtain ⟨β, rfl⟩ := hΨ y
    obtain ⟨γ, rfl⟩ := hΨ z
    rw [← map_mul, ← map_mul, hcc, hcc, hcc, hcc]
    exact hco α β γ
  have key : ∀ α β, (F (Ψ α) + F (Ψ β) - F (Ψ (α * β)) : ℚ) = 4 * (2 * g - 2) *
      genusForm (tensor (α : Aut g)⁻¹) (tensor (β : Aut g)) - N * c * sigma α β := fun α β => by
    have h := hF (Ψ α) (Ψ β)
    rw [hcc, show Surface.HomeoMod.homologySignature Sg.orientation b (Ψ α, Ψ β) = c * sigma α β
      from hc α β, tripleForm_primitive, ← map_mul] at h
    have h' := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at h'
    linarith
  obtain ⟨q, hq⟩ : ∃ q : ℚ, q * (4 * (2 * g - 2)) = 1 := ⟨_, inv_mul_cancel₀ (by
    have : (3 : ℚ) ≤ g := by exact_mod_cast hg
    linarith)⟩
  refine ⟨-(q * (N * c)), fun α => q * F (Ψ α), fun α β => ?_, ?_⟩
  · linear_combination q * key α β + genusForm (tensor (α : Aut g)⁻¹) (tensor (β : Aut g)) * hq
  · have h := key 1 1
    have hR : Ψ (relatorConj g) = 1 := (hΨker _).2 ⟨Surface.surfaceRelator g, fun z => by
      rw [show (relatorConj g : Aut g) z = Surface.surfaceRelator g * z *
        (Surface.surfaceRelator g)⁻¹ from rfl, inv_mul_cancel]
      exact one_mem _⟩
    rw [sigma_eq_zero_left (by simp), Subgroup.coe_one, tensor_one, map_zero, mul_one] at h
    show q * (F (Ψ (relatorConj g)) : ℚ) = 0
    rw [hR, ← map_one Ψ, show (F (Ψ 1) : ℚ) = 0 by simpa using h, mul_zero]

end FurtherTheorems.CassonCore
