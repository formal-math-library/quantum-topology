/-
Algebra homomorphisms out of a stated skein algebra.
-/
import Canon.Skein.StatedAlgebra

/-!
# Lifting maps on stated tangles to the stated skein algebra

An assignment to stated tangles which takes equal values on isotopic tangles, sends the empty
tangle to `1`, turns stacking into multiplication and kills the relators, extends in exactly one
way to a homomorphism of algebras on the stated skein algebra.

## Main statements

* `Export.statedSkein_algHom_ext`: a homomorphism is determined by its values on tangle classes.
* `Export.exists_algHom_statedSkein`: the extension.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {r : Rˣ}
  {B : Type*} [Ring B] [Algebra R B]

/-- Homomorphisms of the stated skein algebra that agree on the classes of tangles are equal. -/
theorem statedSkein_algHom_ext {f g : Skein.StatedSkein o R r →ₐ[R] B}
    (h : ∀ T, f (Skein.StatedSkein.mk o R r T) = g (Skein.StatedSkein.mk o R r T)) : f = g :=
  AlgHom.toLinearMap_injective <|
    Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun q => LinearMap.ext_ring <|
      Quot.inductionOn q h

/-- The linear map on the free module over isotopy classes that extends an assignment. -/
def statedFreeLift (v : Skein.StatedSurfaceTangle I S → B)
    (hiso : ∀ T T', T.IsotopicB T' → v T = v T') :
    (Skein.StatedTangle.Class I (I.boundary S) ℤˣ →₀ R) →ₗ[R] B :=
  Finsupp.linearCombination R (Quot.lift v hiso)

omit [FiniteDimensional ℝ E] in
/-- The linear extension takes the basis vector of a tangle to the value of the tangle. -/
theorem statedFreeLift_single (v : Skein.StatedSurfaceTangle I S → B)
    (hiso : ∀ T T', T.IsotopicB T' → v T = v T') (T : Skein.StatedSurfaceTangle I S) :
    statedFreeLift (R := R) v hiso (Finsupp.single (Quot.mk _ T) 1) = v T := by
  show Finsupp.linearCombination R (Quot.lift v hiso) (Finsupp.single _ 1) = v T
  rw [Finsupp.linearCombination_single, one_smul]

/-- An isotopy invariant, multiplicative assignment which kills the relators extends to a
homomorphism of the stated skein algebra. -/
theorem exists_algHom_statedSkein (v : Skein.StatedSurfaceTangle I S → B)
    (hiso : ∀ T T', T.IsotopicB T' → v T = v T')
    (hone : v (Skein.StatedTangle.empty I (I.boundary S) ℤˣ) = 1)
    (hmul : ∀ T T', v (T.stack T') = v T * v T')
    (hrel : ∀ x ∈ Skein.statedSkeinRelators o R r, statedFreeLift v hiso x = 0) :
    ∃ f : Skein.StatedSkein o R r →ₐ[R] B, ∀ T, f (Skein.StatedSkein.mk o R r T) = v T := by
  have hker : Skein.statedSkeinSubmodule o R r ≤ LinearMap.ker (statedFreeLift v hiso) :=
    Submodule.span_le.2 hrel
  let L : Skein.StatedSkein o R r →ₗ[R] B :=
    (Skein.statedSkeinSubmodule o R r).liftQ (statedFreeLift v hiso) hker
  have hL : ∀ T, L (Skein.StatedSkein.mk o R r T) = v T := statedFreeLift_single v hiso
  refine ⟨AlgHom.ofLinearMap L ((hL _).trans hone) ?_, hL⟩
  refine (LinearMap.map_mul_iff L).2 ?_
  refine Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun a => LinearMap.ext_ring <|
    Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
  induction a using Quot.ind with
  | _ T =>
  induction b using Quot.ind with
  | _ T' =>
  show L (Skein.StatedSkein.mul o R r (Skein.StatedSkein.mk o R r T)
    (Skein.StatedSkein.mk o R r T')) =
      L (Skein.StatedSkein.mk o R r T) * L (Skein.StatedSkein.mk o R r T')
  have hst : Skein.StatedSkein.mul o R r (Skein.StatedSkein.mk o R r T)
      (Skein.StatedSkein.mk o R r T') = Skein.StatedSkein.mk o R r (T.stack T') :=
    (Skein.RelatorAlgebra.mul_mk_single _ _ _ _ _ _ _).trans (by rw [mul_one]; rfl)
  rw [hst, hL, hL, hL, hmul]

end Export
