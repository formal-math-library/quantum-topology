/-
The Burau representation as the sum of a trivial one and the reduced one.
-/
import Canon.Lemmas.Burau.Rep

/-!
# The splitting of the Burau representation

* `Burau.exists_linearEquiv_prod`: where `1 + t + ⋯ + t ^ m` is invertible, the Burau representation
  of the braid group on `m + 1` strands is the sum of a trivial representation of dimension one and
  the reduced Burau representation.
-/

open LaurentPolynomial Matrix

namespace Burau

variable {K : Type*} [CommRing K] {m : ℕ}

/-- The signed differences of the coordinates and the value of the row vector `(1, x, x², …)` are
coordinates where `1 + x + ⋯ + x ^ m` is invertible. -/
theorem bijective_dotProduct_diff {x : K} (hx : IsUnit (∑ j : Fin (m + 1), x ^ j.val)) :
    Function.Bijective fun v : Fin (m + 1) → K => (fixedVec x (m + 1) ⬝ᵥ v,
      fun k : Fin m => (-1) ^ k.val * (v k.succ - v k.castSucc)) := by
  have hD : IsUnit (diffMat K m) := (Matrix.isUnit_iff_isUnit_det _).2 isUnit_det_diffMat
  have h1 : fixedVec x (m + 1) ⬝ᵥ (fun _ => 1) = ∑ j : Fin (m + 1), x ^ j.val := by
    simp [dotProduct, fixedVec]
  constructor
  · intro v w h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have hvw : v - w = (v (Fin.last m) - w (Fin.last m)) • fun _ => (1 : K) := by
      refine Matrix.mulVec_injective_of_isUnit hD ?_
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, diffMat_mulVec]
      funext p
      induction p using Fin.lastCases with
      | last => simp
      | cast k => simpa [Fin.castSucc_ne_last, sub_eq_zero] using congrFun h₂ k
    have h0 := congrArg (fixedVec x (m + 1) ⬝ᵥ ·) hvw
    simp only [dotProduct_sub, dotProduct_smul, h1, smul_eq_mul] at h0
    rw [sub_eq_zero.2 h₁, eq_comm, hx.mul_left_eq_zero] at h0
    rw [← sub_eq_zero, hvw, h0, zero_smul]
  · rintro ⟨c, u⟩
    obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hD (Fin.snoc u 0)
    obtain ⟨s, hs⟩ := hx
    refine ⟨v + ((c - fixedVec x (m + 1) ⬝ᵥ v) * ↑s⁻¹) • fun _ => 1, Prod.ext ?_ ?_⟩
    · simp [dotProduct_add, dotProduct_smul, h1, ← hs]
    · funext k
      have h := congrFun hv k.castSucc
      rw [diffMat_mulVec, Fin.snoc_castSucc, Fin.snoc_castSucc] at h
      simpa using h

/-- **The splitting of the Burau representation** into a trivial representation of dimension one and
the reduced Burau representation, over a ring with a value of `t` for which `1 + t + ⋯ + t ^ m` is
invertible, as over the field of fractions of the Laurent polynomials. -/
theorem exists_linearEquiv_prod (φ : LaurentPolynomial ℤ →+* K)
    (hφ : IsUnit (φ (∑ j ∈ Finset.range (m + 1), T (j : ℤ)))) :
    ∃ e : (Fin (m + 1) → K) ≃ₗ[K] K × (Fin m → K), ∀ (β : Braid.BraidGroup (m + 1)) v,
      e ((burau (m + 1) β).val.map φ *ᵥ v) =
        ((e v).1, (reducedBurau (m + 1) β).val.map φ *ᵥ (e v).2) := by
  let x : Kˣ := Units.map (φ : LaurentPolynomial ℤ →* K) tUnit
  have hx : IsUnit (∑ j : Fin (m + 1), (x : K) ^ j.val) := by
    rw [Fin.sum_univ_eq_sum_range fun j => (x : K) ^ j]
    refine (congrArg IsUnit ?_).mp hφ
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← one_mul (j : ℤ), mul_comm, ← T_pow, map_pow]
    rfl
  let f : (Fin (m + 1) → K) →ₗ[K] K × (Fin m → K) :=
    { toFun v := (fixedVec (x : K) (m + 1) ⬝ᵥ v,
        fun k : Fin m => (-1) ^ k.val * (v k.succ - v k.castSucc))
      map_add' v w := Prod.ext (by simp) (funext fun k => by
        simp only [Pi.add_apply, Prod.mk_add_mk]
        ring)
      map_smul' c v := Prod.ext (by simp) (funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_mk]
        ring) }
  refine ⟨.ofBijective f (bijective_dotProduct_diff hx), fun β v => ?_⟩
  let ρ : Braid.BraidGroup (m + 1) →* (Matrix (Fin m) (Fin m) K)ˣ :=
    (Units.map (φ.mapMatrix (m := Fin m)).toMonoidHom).comp (reducedBurau (m + 1))
  have hB : (burau (m + 1) β).val.map φ = (rep x 1 (m + 1) β).val := by
    rw [burau_eq_rep, ← rep_map, map_one]
  have hρ : ∀ i : Fin m, (ρ (Braid.BraidGroup.σ (n := m + 1) i)).val = reducedMat (x : K) i := by
    intro i
    change (reducedBurau (m + 1) (Braid.BraidGroup.σ i)).val.map φ = _
    rw [reducedBurau_σ_val]
    ext k l
    simp only [reducedGeneratorMatrix, reducedMat, Matrix.map_apply, Matrix.of_apply, apply_ite φ,
      map_neg, map_one, map_zero]
    rfl
  obtain ⟨r, hr⟩ := exists_diffMat_mul_rep x ρ hρ β
  refine Prod.ext ?_ (funext fun k => ?_)
  · change fixedVec (x : K) (m + 1) ⬝ᵥ _ = fixedVec (x : K) (m + 1) ⬝ᵥ v
    rw [hB, dotProduct_mulVec, fixedVec_vecMul_rep]
  · have h := congrFun (congrArg (· *ᵥ v) hr) k.castSucc
    simp only [← Matrix.mulVec_mulVec, diffMat_mulVec, lowerBlock_mulVec_snoc,
      Fin.snoc_castSucc] at h
    rw [hB]
    exact h

end Burau
