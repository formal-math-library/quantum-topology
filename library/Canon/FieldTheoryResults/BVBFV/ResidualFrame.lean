/-
Symplectic embeddings of residual coordinates and Lagrangian subspaces of the complement.
-/
import Canon.FieldTheory.BVBFV.BVPushforward
import Canon.FieldTheory.BVBFV.GradedLinearMap
import Canon.FieldTheoryResults.BVBFV.FibreIntegral

/-!
# Frames for residual coordinates

The residual coordinates of a smaller space are embedded into those of a larger one by a matrix that
keeps degrees and the odd symplectic pairing.  A basis of a Lagrangian subspace of the orthogonal of
the image gives linear coordinates there, and formal functions of the larger coordinates are
restricted to the image and the subspace.

## Main definitions

* `FieldTheoryResults.BVBFV.IsSymplecticEmbedding`, `FieldTheoryResults.BVBFV.IsLagrangianFrame`
* `FieldTheoryResults.BVBFV.frameMap`: the linear map that restricts functions to the image and the subspace.
* `FieldTheoryResults.BVBFV.quadraticExponent`, `FieldTheoryResults.BVBFV.IsValueAtHbar`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

/-- The element `s` is the value of the power series `p` at `ħ`: at each order in the vertex
variable finitely many coefficients count, and `s` is their sum with the powers of `ħ`. -/
def IsValueAtHbar (p : PowerSeries StateRing) (s : StateRing) : Prop :=
  ∀ K : ℕ, {j : ℕ | PowerSeries.coeff K (PowerSeries.coeff j p) ≠ 0}.Finite ∧
    PowerSeries.coeff K s =
      ∑ᶠ j : ℕ, hbarMonomial 1 j * PowerSeries.coeff K (PowerSeries.coeff j p)

/-- The quadratic function `(i/ħ) · ½ ∑ q r s t_r t_s` of the coordinates `t` on lines. -/
def quadraticExponent {m : ℕ} (de : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ)
    (B : GradedSpace.{0}) : List (B.prod (lineSpace de)).Point → StateRing
  | [⟨Sum.inr r, x⟩, ⟨Sum.inr s, y⟩] => PowerSeries.C
      (hbarMonomial (Complex.I * ((show ℝ from x) * (show ℝ from y) * q r s : ℝ)) (-1))
  | _ => 0

/-- It has no constant term. -/
theorem quadraticExponent_nil {m : ℕ} (de : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ)
    (B : GradedSpace.{0}) : quadraticExponent de q B [] = 0 := rfl

variable (n : ℕ) {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] (aPart : Set N) {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ']
  (deg : ρ → ℕ) (deg' : ρ' → ℕ)

/-- The matrix `M` embeds the smaller residual coordinates as an odd symplectic subspace into the
larger ones, a unit vector going to its row. -/
def IsSymplecticEmbedding (M : Bool × ι × ρ' → Bool × ι × ρ → ℝ) : Prop :=
  (∀ x y, coordinateDegree deg y ≠ coordinateDegree deg' x → M x y = 0) ∧
    ∀ v w : Bool × ι × ρ' → ℝ, coordinatePairing n deg (∑ x, v x • M x) (∑ x, w x • M x) =
      coordinatePairing n deg' v w

/-- The vectors `e` and `f`, homogeneous of the degrees `de` and `-1 - de`, are a frame for the
image of `M` and the Lagrangian subspace `L` of its orthogonal: `e` spans `L` and is isotropic, `f`
is dual to it, both are orthogonal to the image, and the three together span. -/
def IsLagrangianFrame (M : Bool × ι × ρ' → Bool × ι × ρ → ℝ) (L : Submodule ℝ (Bool × ι × ρ → ℝ))
    {m : ℕ} (de : Fin m → ℤ) (e f : Fin m → Bool × ι × ρ → ℝ) : Prop :=
  Submodule.span ℝ (Set.range e) = L ∧
  (∀ r y, (coordinateDegree deg y ≠ de r → e r y = 0) ∧
    (coordinateDegree deg y ≠ -1 - de r → f r y = 0)) ∧
  (∀ r x, coordinatePairing n deg (e r) (M x) = 0 ∧ coordinatePairing n deg (f r) (M x) = 0) ∧
  (∀ r s, coordinatePairing n deg (e r) (e s) = 0 ∧
    coordinatePairing n deg (e r) (f s) = if r = s then 1 else 0) ∧
  Submodule.span ℝ (Set.range M ∪ Set.range e ∪ Set.range f) = ⊤

/-- The linear map from a line of degree `k` to the multiples of the vector with the residual
coordinates `v`. -/
def lineMap (v : Bool × ι × ρ → ℝ) (k : ℤ) :
    ℝ →ₗ[ℝ] (compositeSpace n N ι ρ aPart deg).degreePart k :=
  ∑ y, if h : coordinateDegree deg y = k then
    toDegreePart (Sum.inl y) h (v y • LinearMap.id (R := ℝ) (M := ℝ)) else 0

/-- The linear map from the smaller coordinates, the composite fields and the lines of `e` to the
larger coordinates and the composite fields. -/
def frameMap (M : Bool × ι × ρ' → Bool × ι × ρ → ℝ) {m : ℕ} (de : Fin m → ℤ)
    (e : Fin m → Bool × ι × ρ → ℝ) :
    GradedLinearMap ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de))
      (compositeSpace n N ι ρ aPart deg) 0 where
  toFun
    | Sum.inl (Sum.inl x) => lineMap n aPart deg (M x) _
    | Sum.inl (Sum.inr a) => toDegreePart (Sum.inr a) (add_zero _).symm
        (LinearMap.id (R := ℝ) (M := sideForms n N (bif a.1 then aPart else aPartᶜ) a.2.2))
    | Sum.inr r => lineMap n aPart deg (e r) _

end FieldTheoryResults.BVBFV
