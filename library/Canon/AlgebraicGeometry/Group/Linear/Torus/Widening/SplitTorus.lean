import Canon.AlgebraicGeometry.Group.Linear.Torus
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Algebra.Field.Rat

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.SplitTorusWidening

/-- `𝔾_m ≅ 𝔾_m^1` over `ℤ`: a unit `u` goes to the one-term family `(u)`.
See more: getz-hahn, Definition 2.30.
Catalogue: nt-def-split-torus-2. -/
def gmIsoSplitTorusOneInt : multiplicativeGroup.{0} ℤ ≅ splitTorus ℤ 1 :=
  NatIso.ofComponents (fun R => MulEquiv.toGrpIso
    { toFun := fun u (_ : Fin 1) => u, invFun := fun t => t 0, left_inv := fun _ => rfl
      right_inv := fun t => funext fun i => by rw [Subsingleton.elim i 0]
      map_mul' := fun _ _ => rfl })
    (fun _ => rfl)

/-- `𝔾_m` over the ring `ℤ` is a split torus; the witness is `gmIsoSplitTorusOneInt`, of rank `1`.
See more: getz-hahn, Definition 2.30.
Catalogue: nt-def-split-torus-2. -/
theorem isSplitTorus_multiplicativeGroup_int : IsSplitTorus (multiplicativeGroup.{0} ℤ) :=
  ⟨1, ⟨gmIsoSplitTorusOneInt⟩⟩

/-- The pair of units `(-1, 1)` of `ℤ`, a point of `𝔾_m^2` over `ℤ` that is not the identity.
See more: getz-hahn, Definition 2.30.
Catalogue: nt-def-split-torus-2. -/
def negOneOne : Fin 2 → ℤˣ :=
  ![-1, 1]

/-- Over `ℤ`, `𝔾_m^2 = Spec ℤ[ℤ^2]`: the `ℤ`-algebra map `ℤ[ℤ^2] → ℤ` that
`splitTorusCorepresentableBy` attaches to the point `(-1, 1)` sends the first basis element
`t_1` of `ℤ[t_1^{±1}, t_2^{±1}]` to `-1`, and the point is not the identity.
See more: getz-hahn, Definition 2.30.
Catalogue: nt-def-split-torus-2. -/
theorem splitTorusCorepresentableBy_int_negOneOne :
    ((splitTorusCorepresentableBy ℤ 2).homEquiv.symm
          (show (splitTorus.{0} ℤ 2 ⋙ forget GrpCat).obj (CommAlgCat.of ℤ ℤ) from negOneOne)).hom
        (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (Pi.single 0 1))) = -1 ∧
      negOneOne ≠ 1 := by
  refine ⟨?_, fun h => ?_⟩
  · change MonoidAlgebra.lift ℤ ℤ (Multiplicative (Fin 2 → ℤ)) _
      (MonoidAlgebra.of ℤ (Multiplicative (Fin 2 → ℤ)) _) = -1
    rw [MonoidAlgebra.lift_of]
    simp [negOneOne, Fin.prod_univ_two]
  · have h0 : ((negOneOne 0 : ℤˣ) : ℤ) = ((1 : ℤˣ) : ℤ) :=
      congrArg (fun t => ((t 0 : ℤˣ) : ℤ)) h
    simp [negOneOne] at h0

/-- The assumption that is dropped fails at this instance: the base ring `ℤ` is not a field.
See more: getz-hahn, §2.5, prose.
Catalogue: nt-def-split-torus-2. -/
theorem not_isField_int : ¬ IsField ℤ :=
  Int.not_isField

/-- Over the field `ℚ`, `splitTorus ℚ 2` is split, by `Iso.refl`.
See more: getz-hahn, Definition 2.30.
Catalogue: nt-def-split-torus-2. -/
theorem isSplitTorus_splitTorus_rat : IsField ℚ ∧ IsSplitTorus (splitTorus.{0} ℚ 2) :=
  ⟨Field.toIsField ℚ, ⟨2, ⟨Iso.refl _⟩⟩⟩

end AlgebraicGeometry.AffineGroupScheme.SplitTorusWidening
