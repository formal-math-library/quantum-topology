/-
The algebraic points of the models of Shimura varieties of tori.
-/
import Canon.Lemmas.Algebra.ComplexAutomorphism
import Canon.Lemmas.ComplementaryLemmas.Shimura.TorusModel

/-!
# The algebraic points of the models of Shimura varieties of tori

The points of the model of the Shimura variety of a torus are defined over the algebraic numbers.

* `ComplementaryLemmas.TorusTower.base_eq_bot`: the fixed numbers are the rational numbers.
* `ComplementaryLemmas.TorusTower.algebraicPoint`: the class of `h` and `1`, over the algebraic numbers.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct ShimuraDatum
open LinearMap.GeneralLinearGroup ComplementaryLemmas.EquivariantFunctions ComplementaryLemmas.AlgebraicSubgroup
open LinearMap (GeneralLinearGroup)
open scoped IsDedekindDomain.FiniteAdeleRing IsMulCommutative

namespace ComplementaryLemmas.TorusTower

/-- The numbers that are fixed by all automorphisms of the complex numbers are the rational
numbers. -/
theorem base_eq_bot : base = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨q, rfl⟩ := Complex.mem_range_algebraMap_rat_of_forall_ringEquiv (z := x) fun σ =>
    hx (.ofRingEquiv (f := σ) fun q => map_ratCast σ q)
  exact SubfieldClass.ratCast_mem ⊥ q

/-- The fixed numbers are algebraic. -/
theorem base_le : base ≤ (algebraicClosure ℚ ℂ).toSubfield := base_eq_bot.trans_le bot_le

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : AlgebraicSubgroup ℚ V} {h : HodgeStructure ℚ V} {χ : (ℂ ≃ₐ[ℚ] ℂ) →* G.points 𝔸ᶠ[ℤ, ℚ]}
  (hχ : ∀ K, IsCyclotomic χ (ratLevel G K))
include hχ

/-- The values of the functions of a level are algebraic numbers. -/
theorem apply_mem_algebraicClosure (K : levels G) (f : levelRing χ K) (t : G.points 𝔸ᶠ[ℤ, ℚ]) :
    f.1 t ∈ (algebraicClosure ℚ ℂ).toSubfield := by
  have := (hχ K).finite
  have h1 : IsAlgebraic base (f.1 t) := ((Algebra.IsIntegral.isIntegral (R := base) f).map
    ((Pi.evalAlgHom base (fun _ => ℂ) t).comp (levelRing χ K).val)).isAlgebraic
  have h2 : Algebra.IsAlgebraic ℚ base := ⟨fun x =>
    (isAlgebraic_algebraMap_iff (algebraMap base ℂ).injective).1
      (mem_algebraicClosure_iff.1 (base_le x.2))⟩
  exact mem_algebraicClosure_iff.2 (h1.restrictScalars ℚ)

/-- The values of functions at `1`, as a point over the algebraic numbers. -/
def algebraicPoint (K : levels G) :
    Spec (.of (algebraicClosure ℚ ℂ).toSubfield) ⟶ Spec (.of (levelRing χ K)) :=
  Spec.map (CommRingCat.ofHom (((Pi.evalAlgHom base (fun _ => ℂ) 1).comp
    (levelRing χ K).val).toRingHom.codRestrict (algebraicClosure ℚ ℂ).toSubfield fun f =>
      apply_mem_algebraicClosure hχ K f 1))

/-- The point lies over the inclusion of the fixed numbers. -/
theorem algebraicPoint_over (K : levels G) : algebraicPoint hχ K ≫ levelOver χ K =
    Spec.map (CommRingCat.ofHom (Subfield.inclusion base_le)) :=
  (Spec.map_comp _ _).symm

/-- The points are compatible. -/
theorem algebraicPoint_transition {K L : levels G} (hKL : K ≤ L) :
    algebraicPoint hχ K ≫ transition χ hKL = algebraicPoint hχ L :=
  (Spec.map_comp _ _).symm

variable [IsMulCommutative (G.points 𝔸ᶠ[ℤ, ℚ])]
  (hh : ∀ g ∈ G.points ℂ, conjHodge h g = h.hodgeActionC)

end ComplementaryLemmas.TorusTower
