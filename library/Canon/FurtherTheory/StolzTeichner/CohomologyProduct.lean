import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.FurtherTheory.StolzTeichner.CohomologyRing
import Canon.FurtherTheory.StolzTeichner.HomotopyRing.Graded

/-!
# The cohomology of a space with coefficients in a ring spectrum, with its products

For a ring spectrum `A` that is a positive Ω-spectrum the groups `Aⁿ(X)` of a manifold `X` are the
homotopy groups `π₋ₙ(A^X)` of the ring spectrum of maps from `X` to `A`, and the product of these
is that of the cohomology classes.

## Main definitions

* `FurtherTheory.IsPositiveOmega`: the positive Ω-spectra among the ring spectra.
* `FurtherTheory.CohomologyGroup A n X`: the group `Aⁿ(X)`, with pullbacks and products.
-/

open CategoryTheory Opposite unitInterval

noncomputable section

namespace FurtherTheory

open FurtherNotions StableConjugation

/-- The adjoint `A_n → ΩA_{n+1}` of the structure map of a ring spectrum. -/
def loopMap (A : CommutativeRingSpectrum) (n : ℕ) :
    C(A.obj.X n, Path (A.obj.base (n + 1)) (A.obj.base (n + 1))) where
  toFun x := ⟨⟨fun t => (underlyingSpectrum.obj A).structMap n (t, x),
      ((underlyingSpectrum.obj A).structMap n).continuous.comp
        (continuous_id.prodMk continuous_const)⟩,
    (underlyingSpectrum.obj A).structMap_zero n x, (underlyingSpectrum.obj A).structMap_one n x⟩
  continuous_toFun := continuous_induced_rng.2 <| ContinuousMap.continuous_of_continuous_uncurry _
    (((underlyingSpectrum.obj A).structMap n).continuous.comp continuous_swap)

/-- The ring spectrum `A` is a positive Ω-spectrum: the maps `A_n → ΩA_{n+1}` are weak equivalences
for `n > 0`.

See more: schwede-symmetric-spectra p.20 -/
def IsPositiveOmega (A : CommutativeRingSpectrum) : Prop :=
  ∀ n, 0 < n → (loopMap A n).IsWeakHomotopyEquiv

/-- The homomorphism of homotopy groups that belongs to a map of ring spectra. -/
def HomotopyPiece.map {R S : OrthogonalRing} (φ : R ⟶ S) (k : ℤ) :
    HomotopyPiece R k →+ HomotopyPiece S k :=
  classLift R.toMatrixGroupSpectrum k
    (fun _ _ hd he p => ofLoop hd he (mapLoop φ.toHom p))
    (fun _ _ _ _ _ _ h => ofLoop_congr _ _
      (h.map fun H => H.compContinuousMap ⟨φ.f _, φ.continuous_f _⟩))
    (fun _ _ _ _ i p q => by
      rw [← ofLoop_transAt]
      refine congrArg (ofLoop _ _) (GenLoop.ext _ _ fun t => ?_)
      change φ.f _ (GenLoop.transAt i p q t) = _
      simp only [GenLoop.transAt, GenLoop.coe_copy]
      exact apply_ite (φ.f _) _ _ _)
    fun _ _ _ _ p => by
      rw [mapLoop_stabilize]
      exact ofLoop_stabilize _ _ _

/-- The cohomology group `Aⁿ(X) = π₋ₙ(A^X)` of a manifold `X` with coefficients in a commutative
ring spectrum `A` that is a positive Ω-spectrum.

See more: schwede-symmetric-spectra p.54
Convention: defined for all spaces and ring spectra; it is the cohomology of `X` if `A` is a positive Ω-spectrum and `X` has the homotopy type of a cell complex. -/
abbrev CohomologyGroup (A : CommutativeRingSpectrum) (n : ℤ) (X : TopCat.{0}) : Type :=
  HomotopyPiece ((functionRing.obj A.obj).obj (op X)) (-n)

/-- The pullback of cohomology classes. -/
def CohomologyGroup.pullback (A : CommutativeRingSpectrum) (n : ℤ) {X Y : TopCat.{0}} (g : Y ⟶ X) :
    CohomologyGroup A n X →+ CohomologyGroup A n Y :=
  HomotopyPiece.map ((functionRing.obj A.obj).map g.op) (-n)

/-- The class `z` of degree `m + n` is the product of the classes `x` and `y` of degrees `m` and
`n`. -/
def CohomologyGroup.IsProduct {A : CommutativeRingSpectrum} {X : TopCat.{0}} {m n : ℤ}
    (x : CohomologyGroup A m X) (y : CohomologyGroup A n X) (z : CohomologyGroup A (m + n) X) :
    Prop :=
  GradedMonoid.mk (A := HomotopyPiece ((functionRing.obj A.obj).obj (op X))) (-(m + n)) z =
    GradedMonoid.mk (-m) x * GradedMonoid.mk (-n) y

end FurtherTheory
