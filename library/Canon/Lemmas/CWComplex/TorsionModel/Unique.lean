/-
Lemmas only: two torsions of one covering differ by a unit.
-/
import Canon.Lemmas.CWComplex.TorsionModel

/-!
# Uniqueness of the torsion of a covering

Two based models of the chains of a covering are homotopy equivalent, so their torsions along a
homomorphism which factors through a ring `Λ` differ by the image of a unit of `Λ`.

## Main results

* `Topology.RelCWComplex.IsModelTorsion.exists_unit_eq`.
-/

open ChainComplex

universe u

namespace Topology.RelCWComplex.IsModelTorsion

variable {F G : Type u} [TopologicalSpace F] [CommGroup G] [MulAction G F]
  [ContinuousConstSMul G F] {K : Type u} [Field K] {Λ : Type u} [CommRing Λ]

/-- **Two torsions of one space** along `ι ∘ ψ` differ by the image under `ι` of a unit. -/
theorem exists_unit_eq (ψ : MonoidAlgebra ℤ G →+* Λ) (ι : Λ →+* K) {τ τ' : K}
    (h : IsModelTorsion F (ι.comp ψ) τ) (h' : IsModelTorsion F (ι.comp ψ) τ') :
    ∃ v : Λˣ, τ = ι v * τ' := by
  obtain ⟨P, N, b, g, ε, hi, hs, ⟨m, hm⟩, rfl⟩ := h
  obtain ⟨Q, N', b', g', ε', hi', hs', ⟨m', hm'⟩, rfl⟩ := h'
  obtain ⟨v, hv⟩ := exists_unit_acyclicTorsion_eq_of_models hi hs hi' hs' b b' (max m m')
    (fun i hi => hm i ((le_max_left m m').trans_lt hi))
    (fun i hi => hm' i ((le_max_right m m').trans_lt hi)) ψ ι
  refine ⟨Units.map (Int.castRingHom Λ).toMonoidHom (ε * ε') * v, ?_⟩
  have hu : ((ε' : ℤ) : K) * ((ε' : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hcast : ι (Units.map (Int.castRingHom Λ).toMonoidHom (ε * ε') : Λˣ) =
      ((ε : ℤ) : K) * ((ε' : ℤ) : K) := by
    show ι ((((ε * ε' : ℤˣ) : ℤ)) : Λ) = _
    rw [map_intCast, Units.val_mul, Int.cast_mul]
  set a := Torsion.acyclicTorsion (ExtendScalars.complex (ι.comp ψ) Q) fun n =>
    ExtendScalars.basis (ι.comp ψ) (b' n)
  rw [Units.val_mul, map_mul, hcast, hv]
  linear_combination -(((ε : ℤ) : K) * ι v * a) * hu

end Topology.RelCWComplex.IsModelTorsion
