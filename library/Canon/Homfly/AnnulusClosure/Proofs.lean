/-
Turaev's theorem on the positive part of the skein of the annulus: proof.
-/
import Canon.Homfly.AnnulusClosure.Statements
import Canon.Lemmas.Homfly.Annulus.TuraevClosure
import Canon.Lemmas.Homfly.PlaneValue.Functional

/-!
# Turaev's theorem: proof

* `Homfly.Annulus.exists_polynomialAlgebra_closureSpan_proved`.
-/

noncomputable section

namespace Homfly.Annulus

open MvPolynomial

-- the instances through which the statement reads scalars and suprema
attribute [local instance 10000] AddMonoidAlgebra.instModule
  ConditionallyCompletePartialOrderSup.toSupSet

/-- **Turaev's theorem.** The closed braids in the annulus span a polynomial algebra on the
closures of the cycles, graded by the number of strands.

Route: the source quotes the theorem from Turaev without a proof.  Here spanning is read off the
cocentre of the Hecke algebras: closing up is a trace that multiplies along a cycle added beside
a braid, so the products of closed cycles fill the span of the closures
(`Homfly.Annulus.map_weightedHomogeneous_eq_closureSpan`).  Independence is shown by the values in
the plane with parallel circles linked around a closed braid
(`Homfly.Annulus.exists_linkingFunctional`): over the fraction field these are Ocneanu traces
against powers of the meridian element, which separate the monomials
(`Homfly.polynomialMap_injective_of_isLocalization`).
Departures: none in the statement. -/
theorem exists_polynomialAlgebra_closureSpan_proved (R : Type*) [CommRing R] (x v s : Rˣ)
    (hR : IsCoefficientRing x v s) :
    (∀ (z : R) (a b c : ClosedSkein region x v z),
      mul x v z (mul x v z a b) c = mul x v z a (mul x v z b c)) ∧
    (∀ (z : R) (a : ClosedSkein region x v z),
      mul x v z (ClosedSkein.mk x v z (ClosedLink.empty region)) a = a ∧
        mul x v z a (ClosedSkein.mk x v z (ClosedLink.empty region)) = a) ∧
    (∀ (z : R) (β : Braid.BraidGroup 0),
      braidClosure x v z β = ClosedSkein.mk x v z (ClosedLink.empty region)) ∧
    ∃ f : MvPolynomial ℕ R →ₗ[R] ClosedSkein region x v ((s : R) - ↑s⁻¹),
      f 1 = ClosedSkein.mk x v _ (ClosedLink.empty region) ∧
      (∀ p q, f (p * q) = mul x v _ (f p) (f q)) ∧
      (∀ m : ℕ, f (X m) = braidClosure x v _
        ((List.finRange (m + 1 - 1)).map (Braid.BraidGroup.σ (n := m + 1))).prod) ∧
      Function.Injective f ∧
      LinearMap.range f = ⨆ n : ℕ, closureSpan x v _ n ∧
      (∀ n : ℕ, (weightedHomogeneousSubmodule R (fun i : ℕ => i + 1) n).map f =
        closureSpan x v _ n) ∧
      iSupIndep fun n : ℕ => closureSpan x v ((s : R) - ↑s⁻¹) n := by
  let _ : Algebra (MvPolynomial (Fin 3) ℤ) R :=
    (eval₂Hom (Int.castRingHom R) ![(x : R), (v : R), (s : R)]).toAlgebra
  have : IsLocalization (Submonoid.closure
      (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℤ) ∪
        Set.range fun r : ℕ => (X 2 : MvPolynomial (Fin 3) ℤ) ^ (2 * (r + 1)) - 1)) R := hR
  have hx : (x : R) = algebraMap (MvPolynomial (Fin 3) ℤ) R (X 0) :=
    (eval₂Hom_X' (Int.castRingHom R) ![(x : R), (v : R), (s : R)] 0).symm
  have hv : (v : R) = algebraMap (MvPolynomial (Fin 3) ℤ) R (X 1) :=
    (eval₂Hom_X' (Int.castRingHom R) ![(x : R), (v : R), (s : R)] 1).symm
  have hs : (s : R) = algebraMap (MvPolynomial (Fin 3) ℤ) R (X 2) :=
    (eval₂Hom_X' (Int.castRingHom R) ![(x : R), (v : R), (s : R)] 2).symm
  refine ⟨fun _ => mul_assoc', fun _ a => ⟨empty_mul a, (mul_comm' a _).trans (empty_mul a)⟩,
    fun z β => ?_,
    ?_⟩
  · have := Braid.BraidGroup.subsingleton_of_le_one (n := 0) (Nat.zero_le 1)
    rw [Subsingleton.elim β 1, braidClosure_zero]
  set z : R := (s : R) - ↑s⁻¹ with hzdef
  obtain ⟨f, hmul, hf1, hX⟩ := exists_polynomialMap (mul x v z)
    (ClosedSkein.mk x v z (ClosedLink.empty region))
    (fun j => braidClosure x v z
      ((List.finRange (j + 1 - 1)).map (Braid.BraidGroup.σ (n := j + 1))).prod)
    mul_assoc' empty_mul mul_comm'
  have himage := map_weightedHomogeneous_eq_closureSpan hmul hf1 hX
  have hM := turaevMonoid_le_nonZeroDivisors
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R hM
  have hz : IsUnit z := by
    have h2 : IsUnit (algebraMap (MvPolynomial (Fin 3) ℤ) R (X 2 ^ (2 * (0 + 1)) - 1)) :=
      IsLocalization.map_units R (⟨_, Submonoid.subset_closure (Or.inr ⟨0, rfl⟩)⟩ :
        Submonoid.closure (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℤ) ∪
          Set.range fun r : ℕ => (X 2 : MvPolynomial (Fin 3) ℤ) ^ (2 * (r + 1)) - 1))
    have e : algebraMap (MvPolynomial (Fin 3) ℤ) R (X 2 ^ (2 * (0 + 1)) - 1) * ↑s⁻¹ = z := by
      rw [map_sub, map_pow, map_one, ← hs, zero_add, mul_one, sq, sub_mul, one_mul, mul_assoc,
        Units.mul_inv, mul_one]
    exact e ▸ h2.mul s⁻¹.isUnit
  have hinj : Function.Injective f := by
    let V := planeValue (F := Set.univ) x v hz
    have hV : ∀ L, V (ClosedSkein.mk x v z L) = planeInvariant x v hz L := planeValue_mk x v hz
    let K := FractionRing R
    have hv2 : ((Units.map (algebraMap R K).toMonoidHom v : Kˣ) : K) ^ 2 ≠ 1 := fun h => by
      have h' : ((algebraMap R K).comp (algebraMap (MvPolynomial (Fin 3) ℤ) R)) (X 1 ^ 2) =
          ((algebraMap R K).comp (algebraMap (MvPolynomial (Fin 3) ℤ) R)) 1 := by
        simp only [map_pow, map_one, RingHom.comp_apply, ← hv]
        exact h
      have := congrArg (eval fun _ => (0 : ℤ))
        (((IsFractionRing.injective R K).comp (IsLocalization.injective R hM)) h')
      simp at this
    have hzz : algebraMap R K z = ((Units.map (algebraMap R K).toMonoidHom s : Kˣ) : K) -
        ((Units.map (algebraMap R K).toMonoidHom s : Kˣ) : K)⁻¹ := by
      rw [hzdef, map_sub, map_units_inv (algebraMap R K) s]; rfl
    obtain ⟨g, hg0, hg⟩ := exists_linkingFunctional hz (algebraMap R K)
      (x' := Units.map (algebraMap R K).toMonoidHom x)
      (v' := Units.map (algebraMap R K).toMonoidHom v) rfl rfl hzz hv2 V hV
    refine polynomialMap_injective_of_isLocalization hM hx hv hs (closure x v z)
      (a := fun j => braidClosure x v z
        ((List.finRange (j + 1 - 1)).map (Braid.BraidGroup.σ (n := j + 1))).prod)
      (closure_one_zero v) (closure_ofBraid_mul_comm v) (closure_cast_mul_cycle v) hmul hf1 hX
      (fun j => ({ toFun := g j, map_add' := map_add (g j)
                   map_smul' := fun r c =>
                     ((g j).map_smulₛₗ r c).trans (Algebra.smul_def r _).symm } :
        ClosedSkein region x v z →ₗ[R] K)) hg0 fun m j β => ?_
    rw [closure_ofBraid]
    exact hg m j β
  refine ⟨f, hf1, hmul, hX, hinj, ?_, himage, ?_⟩
  · rw [range_eq_iSup_map (w := fun i : ℕ => i + 1)]
    exact iSup_congr himage
  · have h := iSupIndep_range_of_injective (w := fun i : ℕ => i + 1) hinj
    simpa only [himage] using h

end Homfly.Annulus
