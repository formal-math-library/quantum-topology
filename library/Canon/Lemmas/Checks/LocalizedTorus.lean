import Canon.Lemmas.QHolonomic.RecurrenceGenerators
import Canon.QHolonomic.LocalizedTorus
import Mathlib.RingTheory.OreLocalization.Ring

/-!
# The localised quantum torus is a localisation

The ring `R(M)[L^±1]` of le-colored-jones-a-polynomial, p. 3, is the quantum torus with the inverses
of the nonzero polynomials in `M` adjoined: a ring homomorphism from the quantum torus that makes
these polynomials invertible extends to it in exactly one way.

## Main result

* `Checks.LocalizedTorus.existsUnique_comp_ofTorus`
-/

open Polynomial QHolonomic SkewMonoidAlgebra Multiplicative Skein

namespace Checks.LocalizedTorus

variable {R : Type*} [CommRing R] [IsDomain R] {S : Type*} [Ring S]

/-- In the quantum torus a power of `L` passes a polynomial in `M` by scaling its variable. -/
theorem e_mul_opM (t : Rˣ) (k : ℤ) (p : R[X]) :
    QuantumTorus.e t detForm (k, 0) * opM t p =
      opM t (p.comp (C ((t ^ (2 * k) : Rˣ) : R) * X)) * QuantumTorus.e t detForm (k, 0) := by
  refine ofTorus_injective t ?_
  rw [map_mul, map_mul, ofTorus_opM, ofTorus_opM, ofTorus_e, SkewMonoidAlgebra.single_mul_single,
    SkewMonoidAlgebra.single_mul_single, ofAdd_smul_algebraMap]
  simp

/-- A ring homomorphism from the polynomials that makes the nonzero ones invertible extends to the
rational functions. -/
theorem exists_comp_algebraMap (t : Rˣ) (f : R[X] →+* S) (hf : ∀ p : R[X], p ≠ 0 → IsUnit (f p)) :
    ∃ φ : ScaledField R t →+* S, ∀ p, φ (algebraMap R[X] (ScaledField R t) p) = f p := by
  let v : nonZeroDivisors R[X] →* Sˣ :=
    { toFun := fun s => (hf s (nonZeroDivisors.ne_zero s.2)).unit
      map_one' := Units.ext (map_one f)
      map_mul' := fun a b => Units.ext (map_mul f (a : R[X]) b) }
  let e : ScaledField R t ≃ₐ[R[X]] Localization (nonZeroDivisors R[X]) :=
    IsLocalization.algEquiv (nonZeroDivisors R[X]) _ _
  refine ⟨(OreLocalization.universalHom f v fun _ => rfl).comp (e : _ →+* _), fun p => ?_⟩
  refine (congrArg _ (e.commutes p)).trans ?_
  exact OreLocalization.universalHom_commutes f v (fun _ => rfl)

omit [IsDomain R] in
/-- Two ring homomorphisms from the quantum torus that agree on the polynomials in `M` and on the
powers of `L` are equal. -/
theorem ringHom_ext {t : Rˣ} {f g : QuantumTorus R t detForm →+* S}
    (hM : ∀ p, f (opM t p) = g (opM t p))
    (hL : ∀ a : ℤ, f (QuantumTorus.e t detForm (a, 0)) = g (QuantumTorus.e t detForm (a, 0))) :
    f = g := by
  have hr (r : R) (P : QuantumTorus R t detForm) (hP : f P = g P) : f (r • P) = g (r • P) := by
    have h := hM (C r)
    rw [opM, Polynomial.aeval_C] at h
    rw [Algebra.smul_def, map_mul, map_mul, h, hP]
  have h1 : Units.map (f : _ →* S) (QuantumTorus.eUnit t detForm (0, 1)) =
      Units.map (g : _ →* S) (QuantumTorus.eUnit t detForm (0, 1)) := by
    refine Units.ext ?_
    have h := hM X
    rw [opM, Polynomial.aeval_X] at h
    exact h
  have h0 (b : ℤ) : f (QuantumTorus.e t detForm (0, b)) = g (QuantumTorus.e t detForm (0, b)) := by
    have h2 : QuantumTorus.eUnit (R := R) t detForm (0, b) =
        QuantumTorus.eUnit t detForm (0, 1) ^ b := by
      rw [QuantumTorus.eUnit_zpow _ (by simp [detForm])]
      simp
    have h3 := congrArg (· ^ b) h1
    simp only [← map_zpow] at h3
    rw [← QuantumTorus.coe_eUnit, h2]
    exact congrArg Units.val h3
  refine RingHom.ext fun P => ?_
  have hP : P ∈ Submodule.span R (Set.range (QuantumTorus.e (R := R) t detForm)) := by
    rw [QuantumTorus.span_e]
    exact Submodule.mem_top
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hP
    have h := QuantumTorus.e_mul_e (R := R) (q := t) (ω := detForm) (a, 0) (0, b)
    rw [Prod.mk_add_mk, add_zero, zero_add] at h
    rw [← one_smul R (QuantumTorus.e t detForm (a, b)), ← Units.val_one,
      ← inv_mul_cancel (t ^ detForm (a, 0) (0, b)), Units.val_mul, mul_smul, ← h]
    exact hr _ _ (by rw [map_mul, map_mul, hL, h0])
  | zero => rw [map_zero, map_zero]
  | add P Q _ _ hP hQ => rw [map_add, map_add, hP, hQ]
  | smul r P _ hP => exact hr r P hP

/-- **The universal property of the localised torus.**  A ring homomorphism from the quantum torus
that makes the nonzero polynomials in `M` invertible extends to the localised torus in exactly one
way. -/
theorem existsUnique_comp_ofTorus (t : Rˣ) (f : QuantumTorus R t detForm →+* S)
    (hf : ∀ p : R[X], p ≠ 0 → IsUnit (f (opM t p))) :
    ∃! g : LocalizedTorus R t →+* S, ∀ P, g (LocalizedTorus.ofTorus t P) = f P := by
  obtain ⟨φ, hφ⟩ := exists_comp_algebraMap t (f.comp (opM t : R[X] →+* QuantumTorus R t detForm)) hf
  let ψ : Multiplicative ℤ →* S :=
    { toFun := fun k => f (QuantumTorus.e t detForm (k.toAdd, 0))
      map_one' := (congrArg f QuantumTorus.e_zero).trans (map_one f)
      map_mul' := fun a b => by
        have h : detForm (a.toAdd, 0) (b.toAdd, 0) = 0 := by simp [detForm]
        rw [← map_mul, QuantumTorus.e_mul_e, h, zpow_zero, Units.val_one, one_smul, toAdd_mul,
          Prod.mk_add_mk, add_zero] }
  have h1 (k : Multiplicative ℤ) (p : R[X]) :
      φ (k • algebraMap R[X] (ScaledField R t) p) * ψ k =
        ψ k * φ (algebraMap R[X] (ScaledField R t) p) := by
    rw [← ofAdd_toAdd k, ofAdd_smul_algebraMap, hφ, hφ]
    exact ((map_mul f _ _).symm.trans (congrArg f (e_mul_opM t _ p).symm)).trans (map_mul f _ _)
  have h2 {x : ScaledField R t} {k : Multiplicative ℤ} : φ (k • x) * ψ k = ψ k * φ x := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R[X]) x
    have hb' : algebraMap R[X] (ScaledField R t) b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have hu : IsUnit (φ (algebraMap R[X] (ScaledField R t) b)) := by
      rw [hφ]
      exact hf b (nonZeroDivisors.ne_zero hb)
    refine hu.mul_right_cancel ?_
    rw [mul_assoc, mul_assoc, ← map_mul φ, div_mul_cancel₀ _ hb', ← h1, ← h1, ← mul_assoc,
      ← map_mul φ, ← smul_mul', div_mul_cancel₀ _ hb']
  let g : LocalizedTorus R t →+* S := liftNCRingHom φ ψ h2
  have hg (k : Multiplicative ℤ) (x : ScaledField R t) : g (single k x) = φ x * ψ k :=
    liftNC_single _ _ _ _
  have hgf (P : QuantumTorus R t detForm) : g (LocalizedTorus.ofTorus t P) = f P := by
    refine RingHom.congr_fun (f := g.comp (LocalizedTorus.ofTorus t : _ →+* _)) ?_ P
    refine ringHom_ext (fun p => ?_) fun a => ?_
    · refine (congrArg g (ofTorus_opM t p)).trans ?_
      rw [hg, map_one, mul_one, hφ]
      rfl
    · refine (congrArg g (ofTorus_e t _)).trans ?_
      simp [hg, ψ]
  refine ⟨g, hgf, fun g' hg' => RingHom.ext fun Y => ?_⟩
  obtain ⟨s, hs, P, hP⟩ := exists_clear_denominators t Y
  rw [← ofTorus_opM] at hP
  have h3 := congrArg g hP
  have h4 := congrArg g' hP
  rw [map_mul, hgf, hgf] at h3
  rw [map_mul, hg', hg'] at h4
  exact (hf s hs).mul_left_cancel (h4.trans h3.symm)

end Checks.LocalizedTorus
