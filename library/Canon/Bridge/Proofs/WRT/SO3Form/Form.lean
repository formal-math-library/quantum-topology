/-
The positive Hermitian form of the standard handlebody and the self-adjoint standard curves.
-/
import Canon.Bridge.Proofs.WRT.SO3Form.RingSymmetry
import Canon.Bridge.Proofs.WRT.SO3Form.Symmetry
import Canon.Bridge.Proofs.WRT.SO3Implementers.CurveOperator
import Canon.Bridge.Proofs.WRT.SO3Implementers.OddTwistPolynomial
import Mathlib.LinearAlgebra.Lagrange

/-!
# The positive form and the standard curves

The positive form on the basis of even colours makes the operators of the curves across a hole,
between two holes and round a hole self-adjoint: the first two have the sectors of bunches, and
the last is a real polynomial in its square, whose entries are symmetric.

## Main results

* `WRT.exists_standardForm`: the form.
-/

noncomputable section

open CategoryTheory Module Finset Polynomial Canon
open Canon.PlanarMatching (petalSize)
open Canon.BHMVPlanar (petalVector)
open Canon.Skein.Encircling (loopEigen)
open Canon.StrandShift (bundleEnd)
open Canon.StandardSurface (arcCurve gapSet sqDist innerRadius plane)
open Canon.RegularFunction (incl)
open scoped Manifold ContDiff

namespace WRT

variable {m g : ℕ}

section Gram

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
  {B : Basis ι ℂ V} {w : ι → ℝ}

/-- A real polynomial in a self-adjoint operator is self-adjoint. -/
theorem weightedForm_aeval_apply {S : Module.End ℂ V}
    (hS : ∀ v u, weightedForm B w (S v) u = weightedForm B w v (S u)) (P : ℝ[X]) :
    ∀ v u, weightedForm B w (aeval S (P.map Complex.ofRealHom) v) u =
      weightedForm B w v (aeval S (P.map Complex.ofRealHom) u) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    intro v u
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply, hP v u, hQ v u]
  | monomial n a =>
    have hpow : ∀ v u, weightedForm B w ((S ^ n) v) u = weightedForm B w v ((S ^ n) u) := by
      induction n with
      | zero => simp
      | succ n ih =>
        intro v u
        rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hS, ← Module.End.mul_apply,
          ← Module.End.mul_apply, ← pow_succ', ← pow_succ]
    intro v u
    simp [Polynomial.map_monomial, Polynomial.aeval_monomial, Module.End.mul_apply,
      Module.algebraMap_end_apply, map_smulₛₗ, hpow v u, Complex.conj_ofReal, -Complex.coe_smul]

/-- An operator that is a real polynomial in its square is self-adjoint when the square is. -/
theorem weightedForm_apply_eq_of_sq {A : ℂˣ} (hA : IsPrimitiveRoot A (2 * (2 * m + 1)))
    {T : Module.End ℂ V}
    (hT : ∀ Q : ℂ[X], (∀ j < m, Q.eval (loopEigen A j) = 0) → aeval T Q = 0)
    (hsq : ∀ v u, weightedForm B w (T (T v)) u = weightedForm B w v (T (T u))) (v u : V) :
    weightedForm B w (T v) u = weightedForm B w v (T u) := by
  have hN : 2 * (2 * m + 1) ≠ 0 := by omega
  choose r hr using fun j => loopEigen_mem_real hN (IsPrimitiveRoot.coe_units_iff.2 hA) j
  have hinj : Set.InjOn (fun j => r j ^ 2) (range m : Finset ℕ) := fun i hi j hj h =>
    Skein.injOn_sq_loopEigen_of_odd hA hi hj (by
      simp only [← hr, Complex.ofRealHom_eq_coe]
      exact_mod_cast h)
  set P := Lagrange.interpolate (range m) (fun j => r j ^ 2) r
  have hTP : T = aeval (T * T) (P.map Complex.ofRealHom) := by
    have h := hT (X - (P.map Complex.ofRealHom).comp (X * X)) fun j hj => by
      rw [eval_sub, eval_X, eval_comp, eval_mul, eval_X, ← hr j, Complex.ofRealHom_eq_coe,
        ← Complex.ofReal_mul, ← sq, Polynomial.eval_map, ← Complex.ofRealHom_eq_coe (r j ^ 2),
        Polynomial.eval₂_at_apply,
        Lagrange.eval_interpolate_at_node _ hinj (mem_range.2 hj), Complex.ofRealHom_eq_coe,
        sub_self]
    rwa [map_sub, aeval_X, aeval_comp, map_mul, aeval_X, sub_eq_zero] at h
  rw [hTP]
  exact weightedForm_aeval_apply (S := T * T) hsq P v u

end Gram

variable {A : ℂˣ} {δ : ℂ}

/-- **The form of the standard handlebody.**  At the root of the positive theory the state space
of the standard handlebody has a positive Hermitian form in which the operators of the curves
across one hole, between two holes and round one hole are self-adjoint. -/
theorem exists_standardForm (hm : 1 ≤ m) (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hA : -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) =
      ((2 * Real.cos (Real.pi / (2 * m + 1)) : ℝ) : ℂ)) :
    ∃ B₀ : bhmvStateSpace ℂ A [g] →ₗ[ℂ] bhmvStateSpace ℂ A [g] →ₛₗ[starRingEnd ℂ] ℂ,
      (∀ v w, B₀ w v = starRingEnd ℂ (B₀ v w)) ∧ (∀ v, v ≠ 0 → 0 < (B₀ v v).re) ∧
      ∀ γ : SimpleClosedCurve (𝓡 2) (HandlebodyProfile.Surface g),
        ((∃ k, ∃ hk : k < g, γ = arcCurve g true hk) ∨
          (∃ k, k + 1 < g ∧ γ.range = gapSet g k) ∨
          ∃ k, k < g ∧ γ.range =
            {p | 0 < incl p 2 ∧ sqDist k (k + 1) (plane p) = innerRadius k (k + 1) ^ 2}) →
        ∀ v w, B₀ (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
            (Canon.SkeinAlgebra.mk _ ℂ A γ.flatLift) v) w =
          B₀ v (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
            (Canon.SkeinAlgebra.mk _ ℂ A γ.flatLift) w) := by
  classical
  obtain ⟨δ, hδA⟩ : ∃ δ : ℂ, δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) := ⟨_, rfl⟩
  have hδc : δ = ((2 * Real.cos (Real.pi / (2 * m + 1)) : ℝ) : ℂ) := hδA.trans hA
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ∀ n k : ℕ, (TLCat.of δ n ⟶ TLCat.of δ k) →ₗ[ℂ]
      (TLCat.of δ k ⟶ TLCat.of δ n),
      ∀ n k (D : PlanarMatching n k), Φ n k (TL.diagram δ D) = TL.diagram δ D.reflect :=
    ⟨fun n k => (TL.basis δ n k).constr ℂ fun D => TL.diagram δ D.reflect,
      fun n k D => by rw [← TL.basis_apply, Basis.constr_basis]⟩
  obtain ⟨f, ψ, w, B, hf, hfix, hidem, hψ, hB, hw, hBψ⟩ :=
    exists_evenBasis (g := g) hm hord hδA hδc hΦ
  refine ⟨weightedForm B w, weightedForm_conj, fun v => weightedForm_pos hw, fun γ hγ => ?_⟩
  have hq : ∀ d : ℕ, 0 < d → d < 2 * m + 1 → qInt (A ^ 2) (d : ℤ) ≠ 0 := fun d h1 h2 =>
    qInt_ne_zero_of_lt hδA hδc h1 h2
  have hδq : δ = -qInt (A ^ 2) 2 := hδA.trans (BHMVPlanar.neg_qInt_sq_two A)
  have hδ0 : δ ≠ 0 := hδq ▸ neg_ne_zero.2 (hq 2 two_pos (by omega))
  have hδR : δ ∈ Complex.ofRealHom.range := loop_mem_real hδc
  have hδA' : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := hδA.trans (by ring)
  obtain ⟨τ, hτ, hτmul, hτone, hτsh, hτcup, hτcap⟩ := TL.exists_stableReflect hΦ
  set Ψ := bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
  have hΨ := isTQFTOperator_bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
  set S := TL.stableStrands δ
  have hτP : ∀ i a, τ (S.sh i (S.projection (A ^ 2) a)) = S.sh i (S.projection (A ^ 2) a) :=
    fun i a => by
    rw [StrandShift.antiMap_sh S hτsh,
      StrandShift.antiMap_projection (A ^ 2) S hτmul hτone hτsh hτcup hτcap]
  have hle : ∀ (x : EvenPath m g) (j : Fin g), evenPetals x j < 2 * m + 1 := fun x j => by
    have := (evenPetals_spec hm x j).2
    omega
  have hmem : ∀ (x : EvenPath m g) (j : Fin g), S.projection (A ^ 2) (evenPetals x j) ∈
      TL.stableIntegralHoms Complex.ofRealHom.range δ (evenPetals x j) (evenPetals x j) :=
    fun x j => TL.projection_mem_stableIntegralHoms hδR (fun d _ => qInt_mem_real hδA hδc)
      (hle x j)
  have hsum : ∀ (x : EvenPath m g) t,
      ∑ s ∈ range t, x.1.bundles s = bundleEnd (evenPetals x) t := fun x t =>
    sum_congr rfl fun s _ => rfl
  rcases hγ with ⟨k, hk, rfl⟩ | ⟨k, hk, hγ⟩ | ⟨k, hk, hγ⟩
  · refine weightedForm_apply_eq hBψ (exists_mem_apply_eq_of_sectors hm hord hδA hδc hΦ hf hfix
      hψ hB (s := 2 * k) (s' := 2 * k + 1) (by omega) fun x => ?_)
    obtain ⟨P, hP, hPe⟩ := hmem x ⟨k, hk⟩
    simp only [LinearMap.restrictScalars_apply] at hPe
    have hb : x.1.bundles (2 * k) = evenPetals x ⟨k, hk⟩ := (x.1.bundles_two_mul ⟨k, hk⟩).1
    refine ⟨bundleEnd (evenPetals x) (2 * k), evenPetals x ⟨k, hk⟩, hsum x _, ?_,
      BHMVPlanar.hasBunchSectors_arcCurve hΨ hδA' hδ0 _ hk, P, hP, ?_, fun t h1 h2 => ?_,
      fun u hu => ?_⟩
    · rw [sum_range_succ, hsum, hb]
    · rw [← hτ, hPe, ← S.sh_zero (S.projection (A ^ 2) _), hτP]
    · obtain rfl : t = 2 * k := by omega
      rw [hsum, hb, hPe, ← map_mul, S.projection_mul_self hδq hq (hle x ⟨k, hk⟩)]
    · have := hu (2 * k) (by omega)
      rwa [hsum, hb, ← hPe] at this
  · refine weightedForm_apply_eq hBψ (exists_mem_apply_eq_of_sectors hm hord hδA hδc hΦ hf hfix
      hψ hB (s := 2 * k + 1) (s' := 2 * k + 3) (by omega) fun x => ?_)
    set a := evenPetals x ⟨k, k.lt_succ_self.trans hk⟩ with ha
    set b := evenPetals x ⟨k + 1, hk⟩ with hb'
    obtain ⟨P, hP, hPe⟩ : S.projection (A ^ 2) a * S.sh a (S.projection (A ^ 2) b) ∈
        TL.stableIntegralHoms Complex.ofRealHom.range δ (a + b) (a + b) :=
      TL.mul_mem_stableIntegralHoms hδR (TL.pad_mem_stableIntegralHoms rfl rfl (hmem x _))
        (TL.sh_mem_stableIntegralHoms a (hmem x _))
    simp only [LinearMap.restrictScalars_apply] at hPe
    have hb1 : x.1.bundles (2 * k + 1) = a := (x.1.bundles_two_mul ⟨k, _⟩).2
    have hb2 : x.1.bundles (2 * k + 2) = b := (x.1.bundles_two_mul ⟨k + 1, hk⟩).1
    refine ⟨bundleEnd (evenPetals x) (2 * k + 1), a + b, hsum x _, ?_,
      BHMVPlanar.hasBunchSectors_gapCurve hΨ hδA' hδ0 _ hk hγ, P, hP, ?_, fun t h1 h2 => ?_,
      fun u hu => ?_⟩
    · rw [sum_range_succ, sum_range_succ, hsum, hb1, hb2, add_assoc]
    · rw [← hτ, hPe, hτmul, hτP, ← S.sh_zero (S.projection (A ^ 2) a), hτP, S.sh_zero,
        S.projection_comm (A ^ 2) _ le_rfl]
    · rw [hPe, map_mul]
      rcases (show t = 2 * k + 1 ∨ t = 2 * k + 1 + 1 by omega) with rfl | rfl
      · rw [hsum, hb1, ← mul_assoc, ← map_mul, S.projection_mul_self hδq hq (hle x _)]
      · rw [sum_range_succ, hsum, hb2, hb1, S.sh_add,
          ← map_mul, ← map_mul, ← mul_assoc,
          ← S.projection_comm (A ^ 2) (S.projection (A ^ 2) b) le_rfl, mul_assoc,
          ← map_mul (S.sh a), S.projection_mul_self hδq hq (hle x _)]
    · have h₁ := hu (2 * k + 1) (by omega)
      have h₂ := hu (2 * k + 1 + 1) (by omega)
      rw [hsum, hb1] at h₁
      rw [sum_range_succ, hsum, hb2, hb1] at h₂
      rw [hPe, map_mul, S.sh_sh rfl, mul_assoc, h₂, h₁]
  · set T := Ψ (Canon.SkeinAlgebra.mk _ ℂ A γ.flatLift) with hT
    refine weightedForm_apply_eq_of_sq (IsPrimitiveRoot.coe_units_iff.1 hord) (fun Q hQ => ?_)
      (weightedForm_apply_eq (T := T * T) hBψ fun x z => ?_)
    · have hker : ∀ Q : ℂ[X], aeval (Canon.SkeinAlgebra.mk (StandardCollar.orientation g) ℂ A
          γ.flatLift) Q ∈ Canon.QuantumRep.nullSkeinIdeal (StandardCollar.orientation g) ℂ A →
          aeval (Ψ (Canon.SkeinAlgebra.mk _ ℂ A γ.flatLift)) Q = 0 := fun Q hQ => by
        have h0 := (Canon.QuantumRep.mem_nullSkeinIdeal _ ℂ A).1 hQ (StandardCollar.surface g) [g]
          (StandardCollar.collar g) (StandardCollar.isBoundaryCollar g) id contMDiff_id
          Function.injective_id (isOrientationPreserving_id _)
        change Ψ (Canon.SkeinAlgebra.inducedMap ℂ A contMDiff_id Function.injective_id
          (isOrientationPreserving_id (StandardCollar.orientation g)) _) = 0 at h0
        rwa [Canon.SkeinAlgebra.map_id_apply, ← aeval_algHom_apply] at h0
      obtain ⟨hS, hC⟩ := HeegaardSplitting.aeval_flatLift_chebyshev_mem_nullSkeinIdeal
        (oF := Manifold.Orientation.ofOther (StandardCollar.orientation g)) hm hord γ
      rw [Manifold.Orientation.toOther_ofOther] at hS hC
      exact Skein.aeval_eq_zero_of_eval_loopEigen_of_odd (IsPrimitiveRoot.coe_units_iff.1 hord)
        (hker _ hS) (hker _ hC) hQ
    · simp only [Module.End.mul_apply, hB]
      exact BHMVPlanar.exists_mem_apply_eq_of_ring hm hδA hδ0 hδR
        (fun _ ⟨t, ht⟩ => ⟨t⁻¹, by rw [map_inv₀, ht]⟩) hΦ hΨ hk hγ (evenPetals_spec hm x)
        (evenPetals_spec hm z) (hf x) (hf z) (hidem x) (hidem z) (hψ z) (hψ x)

end WRT

end
