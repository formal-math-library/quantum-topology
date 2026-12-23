import Canon.AlgebraicGeometry.Spectral.Cospectrum
import Mathlib.RingTheory.PowerSeries.Basic

universe u

open EInfinityRingSpace

namespace HT.Witnesses.AlgebraicGeometry.Spectral.Cospectrum

variable (P : Operad.EInfinityPair.{u})

/-- The ring structure of `R` on the carrier of `R` as an `E∞` ring space. -/
instance discreteCommRing (R : Type u) [CommRing R] : CommRing (ofCommRing P R).carrier :=
  inferInstanceAs (CommRing R)

/-- The carrier of a discrete ring, as an `E∞` ring space, is discrete. -/
instance discreteTopology (R : Type u) [CommRing R] :
    DiscreteTopology (ofCommRing P R).carrier := ⟨rfl⟩

/-- A discrete space has only constant paths. -/
theorem eq_of_joined_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X] {a b : X}
    (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  simpa using PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)

/-- `π₀` of a discrete ring `R`, regarded as an `E∞` ring space, is `R` itself. -/
def discretePi0Equiv (R : Type u) [CommRing R] :
    ZerothHomotopy (ofCommRing P R).carrier ≃ R where
  toFun := ZerothHomotopy.lift (fun x => (show R from x)) fun _ _ h =>
    eq_of_joined_discrete (X := (ofCommRing P R).carrier) ⟨h⟩
  invFun x := ZerothHomotopy.mk (show (ofCommRing P R).carrier from x)
  left_inv x := by induction x; rfl
  right_inv _ := rfl

/-- The commutative ring `π₀R = R` of a discrete ring `R`. -/
def discretePi0 (R : Type u) [CommRing R] : (ofCommRing P R).Pi0Ring where
  ring := CommRingCat.of R
  equiv := (discretePi0Equiv P R).symm
  map_add x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P R).carrier))
    (by simp [Fin.sum_univ_two] : (x + y : R) = ∑ i, ![x, y] i)
  map_mul x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P R).carrier))
    (by simp [Fin.prod_univ_two] : (x * y : R) = ∏ i, ![x, y] i)

variable {P} in
/-- A ring map of discrete rings as a map of `E∞` ring spaces. -/
def discreteHom {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    Hom (ofCommRing P R) (ofCommRing P S) where
  toContinuousMap := ⟨fun x => (φ x : S), continuous_of_discreteTopology⟩
  isHom_add := by
    intro _ _ y; show φ (∑ i, y i) = ∑ i, φ (y i); exact map_sum φ y _
  isHom_mul := by
    intro _ _ y; show φ (∏ i, y i) = ∏ i, φ (y i); exact map_prod φ y _

/-- The `(t)`-adic topology on `π₀ k⟦t⟧ = k⟦t⟧` is adic, with ideal of definition `(t)`. -/
theorem isAdicTopology_powerSeries (k : Type u) [CommRing k] :
    @IsAdicTopology (discretePi0 P (PowerSeries k)).ring _
      (Ideal.span {(PowerSeries.X : PowerSeries k)}).adicTopology :=
  ⟨Ideal.span {PowerSeries.X}, ⟨Submodule.fg_span_singleton _, rfl⟩⟩

/-- `A = C^∨ = k⟦t⟧` (dual of the divided power coalgebra `Γ*_k(k)`), as an
adic `E∞`-algebra over the discrete ring `k`: `π₀ = k⟦t⟧` with the `(t)`-adic topology, unit
`k → k⟦t⟧` the constant power series. -/
noncomputable def powerSeriesAlgebra (k : Type u) [CommRing k] :
    AdicEInfinityAlgebra (ofCommRing P k) where
  ring := ofCommRing P (PowerSeries k)
  pi0 := discretePi0 P (PowerSeries k)
  top := (Ideal.span {(PowerSeries.X : PowerSeries k)}).adicTopology
  isAdicTopology := isAdicTopology_powerSeries P k
  unit := discreteHom (PowerSeries.C (R := k))

/-- `π₀k⟦t⟧` is nonzero for a nontrivial `k`: this adic algebra is not the zero ring. -/
theorem powerSeriesAlgebra_pi0_nontrivial (k : Type u) [CommRing k] [Nontrivial k] :
    Nontrivial (powerSeriesAlgebra P k).pi0.ring :=
  inferInstanceAs (Nontrivial (PowerSeries k))

end HT.Witnesses.AlgebraicGeometry.Spectral.Cospectrum
