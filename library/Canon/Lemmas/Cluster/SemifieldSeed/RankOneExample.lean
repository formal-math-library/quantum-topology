/-
The seed of rank one with trivial coefficients.
-/
import Canon.Cluster.SemifieldSeed
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The cluster algebra of rank one with trivial coefficients

One exchangeable variable `x`, mutated to `2 / x`.
-/

namespace Cluster.SemifieldSeed

noncomputable section

open ClusterAlgebra

namespace RankOneExample

/-- The trivial semifield. -/
abbrev P := TropicalSemifield (Fin 0)

/-- The group ring of the trivial semifield is a domain. -/
theorem isDomain : IsDomain (MonoidAlgebra ℤ P) :=
  (MonoidAlgebra.uniqueRingEquiv P : MonoidAlgebra ℤ P ≃+* ℤ).toMulEquiv.isDomain ℤ

attribute [local instance] isDomain

/-- The field of rational functions in one variable over `ℤP`. -/
abbrev F := FractionRing (MvPolynomial (Fin 1) (MonoidAlgebra ℤ P))

/-- The seed `(x)` of rank one. -/
def seed : SemifieldSeed P F (Fin 1) where
  x i := algebraMap (MvPolynomial (Fin 1) (MonoidAlgebra ℤ P)) F (MvPolynomial.X i)
  y := 1
  B := 0
  algebraicIndependent := (MvPolynomial.algebraicIndependent_X (Fin 1) (MonoidAlgebra ℤ P)).map'
    (f := IsScalarTower.toAlgHom (MonoidAlgebra ℤ P) _ F) (IsFractionRing.injective _ F)
  generates := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A :=
      MvPolynomial (Fin 1) (MonoidAlgebra ℤ P)) z
    have h : ∀ a : MvPolynomial (Fin 1) (MonoidAlgebra ℤ P), algebraMap _ F a ∈
        Subfield.closure (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪ Set.range fun i =>
          algebraMap (MvPolynomial (Fin 1) (MonoidAlgebra ℤ P)) F (MvPolynomial.X i)) := by
      intro a
      induction a using MvPolynomial.induction_on with
      | C r =>
        exact Subfield.subset_closure (Or.inl ⟨r, IsScalarTower.algebraMap_apply _ _ _ r⟩)
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | mul_X a i ha =>
        rw [map_mul]
        exact mul_mem ha (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
    exact div_mem (h a) (h b)
  skewSymmetrizable := ⟨1, fun _ => one_pos, fun _ _ => by simp⟩

/-- Every coefficient of the trivial semifield is `1` in the field. -/
theorem coeff_eq_one (p : P) : (coeff p : F) = 1 := by
  rw [Subsingleton.elim p 1, map_one]

/-- The mutation replaces `x` by `2 / x`. -/
theorem mutate_x : (seed.mutate 0).x 0 = 2 / seed.x 0 := by
  simp [mutate, exchangeVariable, seed, coeff_eq_one, one_add_one_eq_two]

/-- The cluster variable is non-zero. -/
theorem x_ne_zero : seed.x 0 ≠ 0 := seed.algebraicIndependent.ne_zero 0

/-- The number `2` is non-zero in the group ring. -/
theorem two_ne : (2 : MonoidAlgebra ℤ P) ≠ 0 := fun h => by
  simpa using congrArg (MonoidAlgebra.uniqueRingEquiv P : MonoidAlgebra ℤ P ≃+* ℤ) h

/-- The number `2` is non-zero in the field. -/
theorem two_ne_F : (2 : F) ≠ 0 := fun h => two_ne <| by
  refine MvPolynomial.C_injective (Fin 1) _ (IsFractionRing.injective _ F ?_)
  simpa [map_ofNat] using h

/-- The mutated variable differs from the initial one. -/
theorem two_div_ne : 2 / seed.x 0 ≠ seed.x 0 := by
  intro h
  rw [div_eq_iff x_ne_zero] at h
  have h' : algebraMap (MvPolynomial (Fin 1) (MonoidAlgebra ℤ P)) F 2 =
      algebraMap (MvPolynomial (Fin 1) (MonoidAlgebra ℤ P)) F
        (MvPolynomial.X 0 * MvPolynomial.X 0) := by
    simpa [seed, map_ofNat] using h
  have h2 := congrArg (MvPolynomial.eval fun _ => (0 : MonoidAlgebra ℤ P))
    (IsFractionRing.injective _ F h')
  simp at h2
  exact two_ne (by simpa [map_ofNat] using h2)

/-- Mutating twice gives the seed back. -/
theorem mutate_mutate : (seed.mutate 0).mutate 0 = seed := by
  refine SemifieldSeed.ext (funext fun i => ?_) (Subsingleton.elim _ _)
    (Matrix.ext fun i j => ?_)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have h : (seed.mutate 0).B 0 0 = 0 := (seed.mutate 0).B_self 0
    rw [show ((seed.mutate 0).mutate 0).x 0 = (seed.mutate 0).exchangeVariable 0 by simp [mutate]]
    simp [exchangeVariable, h, coeff_eq_one, mutate_x, one_add_one_eq_two]
    field_simp [x_ne_zero, two_ne_F]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [((seed.mutate 0).mutate 0).B_self, seed.B_self]

/-- The only seeds reachable are the initial one and its mutation. -/
theorem reachable_cases {S : SemifieldSeed P F (Fin 1)} (h : seed.Reachable S) :
    S = seed ∨ S = seed.mutate 0 := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hk ih =>
    obtain ⟨k, rfl⟩ := hk
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rcases ih with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl mutate_mutate

/-- The cluster variables are `x` and `2 / x`. -/
theorem clusterVariables_eq : seed.clusterVariables = {seed.x 0, 2 / seed.x 0} := by
  ext z
  constructor
  · intro hz
    obtain ⟨S, hS, i, rfl⟩ := Set.mem_iUnion₂.1 hz
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rcases reachable_cases hS with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr mutate_x
  · rintro (rfl | rfl)
    · exact Set.mem_biUnion (Relation.ReflTransGen.refl) ⟨0, rfl⟩
    · exact Set.mem_biUnion (Relation.ReflTransGen.single ⟨0, rfl⟩) ⟨0, mutate_x⟩

/-- The variable `x` as a vertex. -/
def vx : {z : F // z ∈ seed.clusterVariables} :=
  ⟨seed.x 0, clusterVariables_eq ▸ Or.inl rfl⟩

/-- The variable `2 / x` as a vertex. -/
def vx' : {z : F // z ∈ seed.clusterVariables} :=
  ⟨2 / seed.x 0, clusterVariables_eq ▸ Or.inr rfl⟩

end RankOneExample

end

end Cluster.SemifieldSeed
