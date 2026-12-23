/-
The first crystalline class of a function.
-/
import Canon.Lemmas.ComplementaryLemmas.Crystalline.Comparison
import Canon.Lemmas.ComplementaryLemmas.Crystalline.PowerDifference
import Canon.Lemmas.ComplementaryLemmas.Crystalline.Value

/-!
# The first crystalline class of a function

A function `s` on a scheme over a perfect field of characteristic `p` has a first crystalline class:
the difference of the `p`-th powers of two liftings of `s` to a thickening, divided by `p`. Its de
Rham value is `s ^ (p - 1) ds`.

## Main results

All names are in `ComplementaryLemmas.Crystalline`.

* `powerCocycle s`: the cocycle of a function.
* `isDeRhamValue_powerCocycle`: its de Rham value.
-/

universe u

open CategoryTheory AlgebraicGeometry AbelianScheme KaehlerDifferential
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.Crystalline

open DeRham Thickening DividedPowerLog

variable {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {X : Over (Spec (.of k))} (s : Γ(X.left, ⊤))

/-- A lifting of a function on `X` to a thickening. -/
def functionLift (T : Thickening p X) : T.sections :=
  (surjective_proj T (valueHom T s)).choose

theorem proj_functionLift (T : Thickening p X) : T.proj (functionLift s T) = valueHom T s :=
  (surjective_proj T (valueHom T s)).choose_spec

variable {T T' : Thickening p X}

/-- The difference of two liftings. -/
theorem sub_functionLift_mem (u : T ⟶ T') :
    sectionsHom u (functionLift s T) - functionLift s T' ∈ RingHom.ker T'.proj := by
  rw [RingHom.mem_ker, map_sub, proj_sectionsHom, proj_functionLift, proj_functionLift,
    residueHom_valueHom, sub_self]

/-- **The cocycle of a function**: the difference of the `p`-th powers of two liftings, divided by
`p`. -/
def powerCocycle : cocycles p X :=
  ⟨fun T T' u => powerDifference T'.dpow p (functionLift s T')
      (sectionsHom u (functionLift s T) - functionLift s T'), fun T T' T'' u v => by
    have h : T'.dpow.IsDPMorphism T''.dpow (sectionsHom v) := Hom.isDPMorphism v
    have h1 : sectionsHom v (sectionsHom u (functionLift s T) - functionLift s T') ∈
        RingHom.ker T''.proj := h.1 (Ideal.mem_map_of_mem _ (sub_functionLift_mem s u))
    have h2 := powerDifference_add T''.dpow hp.out (functionLift s T'')
      (sub_functionLift_mem s v) h1
    rw [map_sub, add_sub_cancel, sub_add_sub_cancel'] at h2
    change powerDifference T''.dpow p (functionLift s T'') (sectionsHom v (sectionsHom u
      (functionLift s T)) - functionLift s T'') = sectionsHom v (powerDifference T'.dpow p _ _) + _
    rw [map_powerDifference T'.dpow h _ (sub_functionLift_mem s u), h2, map_sub]⟩

/-- The difference of the pull-backs of a lifting by two morphisms. -/
theorem sub_mem_ker (u v : T ⟶ T') : sectionsHom u (functionLift s T) -
    sectionsHom v (functionLift s T) ∈ RingHom.ker T'.proj := by
  have h := sub_mem (sub_functionLift_mem s u) (sub_functionLift_mem s v)
  rwa [sub_sub_sub_cancel_right] at h

/-- The difference of the values of the cocycle of a function at two morphisms. -/
theorem powerCocycle_sub (u v : T ⟶ T') :
    (powerCocycle s).1 T T' u - (powerCocycle s).1 T T' v =
      powerDifference T'.dpow p (sectionsHom v (functionLift s T))
        (sectionsHom u (functionLift s T) - sectionsHom v (functionLift s T)) := by
  have h := powerDifference_add T'.dpow hp.out (functionLift s T') (sub_functionLift_mem s v)
    (sub_mem_ker s u v)
  rw [add_sub_cancel, sub_add_sub_cancel'] at h
  exact sub_eq_iff_eq_add.2 h

attribute [local instance] sectionsAlgebra

/-- On an affine open, the lifting of a function is its restriction. -/
theorem functionLift_trivialThickening (U : X.left.affineOpens) :
    functionLift s (trivialThickening p U) = restrictSections X (le_top : U.1 ≤ ⊤) s :=
  (proj_functionLift s (trivialThickening p U)).trans (valueHom_trivialThickening U s)

/-- The cocycle of a function vanishes at the inclusions of affine opens. -/
theorem powerCocycle_restriction {U V : X.left.affineOpens} (h : V.1 ≤ U.1) :
    (powerCocycle s).1 _ _ (restriction p h) = 0 := by
  have h1 : sectionsHom (restriction p h) (functionLift s (trivialThickening p U)) =
      functionLift s (trivialThickening p V) := by
    rw [functionLift_trivialThickening, functionLift_trivialThickening]
    exact restrictSections_comp X le_top h s
  change powerDifference _ p _ (sectionsHom (restriction p h)
    (functionLift s (trivialThickening p U)) - functionLift s (trivialThickening p V)) = 0
  rw [h1, sub_self, powerDifference_zero _ hp.out]

/-- **The de Rham value of the class of a function `s` is `s ^ (p - 1) ds`**. -/
theorem isDeRhamValue_powerCocycle : IsDeRhamValue p (powerCocycle s)
    (fun U => restrictSections X (le_top : U.1 ≤ ⊤) s ^ (p - 1) •
      D k Γ(X.left, U.1) (restrictSections X (le_top : U.1 ≤ ⊤) s), 0) where
  form U := by
    let S := Γ(X.left, U.1)
    let x : S := restrictSections X (le_top : U.1 ≤ ⊤) s
    have h : (x ^ (p - 1)) ⊗ₜ[k] (1 : S) = (x ⊗ₜ[k] (1 : S)) ^ (p - 1) :=
      map_pow (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] S) x (p - 1)
    have h' : RingHom.ker (diagonalThickening p U).proj ^ 2 = ⊥ := ker_toDiagonal_sq S
    refine (cotangentToQuotientSquare_smul_D x (x ^ (p - 1))).trans ?_
    rw [h, powerCocycle_sub, powerDifference_of_sq_eq_zero _ hp.out]
    · rw [functionLift_trivialThickening]
      exact (map_mul _ _ _).trans (congrArg₂ _ (map_pow _ _ _) (map_sub _ _ _))
    · exact (Submodule.mem_bot _).1 (h' ▸ Ideal.pow_mem_pow (sub_mem_ker s _ _) 2)
    · classical exact DividedPowers.OfSquareZero.dpow_of_two_le h' hp.out.two_le _
  function U V W hU hV := by
    refine (map_zero _).trans ?_
    exact ((congrArg₂ _ (powerCocycle_restriction s hV) (powerCocycle_restriction s hU)).trans
      (sub_self _)).symm

end ComplementaryLemmas.Crystalline
