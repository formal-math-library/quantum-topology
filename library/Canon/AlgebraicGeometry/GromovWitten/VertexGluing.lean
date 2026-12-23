/-
Gluing topological vertices along a toric Calabi-Yau threefold.
-/
import Canon.AlgebraicGeometry.GromovWitten.GopakumarVafa
import Canon.AlgebraicGeometry.GromovWitten.ToricThreefold
import Canon.SymmetricFunction.TopologicalVertex.Crystal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Gluing of topological vertices

The partition function of the topological vertex of a smooth toric Calabi-Yau threefold attaches a
partition to every compact invariant curve and a vertex to every fixed point.  It is compared with
the exponential of the connected Gromov-Witten series under `q = e^{iu}`.

## Main definitions

* `GromovWitten.ToricTriangulation.SourceChoice`: one orientation of every interior side.
* `GromovWitten.ToricTriangulation.gluingCoeff`: a coefficient of the glued vertices.
* `GromovWitten.exponentialCoeff`: a coefficient of the exponential of connected series.
* `GromovWitten.phaseExpansion`: the substitution `q = e^{iu}`.
-/

noncomputable section

open TopologicalVertex

namespace GromovWitten

namespace ToricTriangulation

variable (X : ToricTriangulation)

/-- A **choice of a source for every interior side**: one of the two orientations of each.

See more: moop-gromov-witten-donaldson p.25
See more: akmv-topological-vertex p.18 -/
structure SourceChoice where
  /-- The sides with their chosen orientation. -/
  sides : Set X.InteriorSide
  mem_iff_swap_notMem : ∀ e, e ∈ sides ↔ e.swap ∉ sides

/-- Partitions on the sides of all triangles: empty on a side of one triangle only, and transposed
to each other on the two copies of an interior side.

See more: moop-gromov-witten-donaldson p.25
See more: akmv-topological-vertex p.18 -/
def IsGluingLabelling (L : Fin X.numTriangles × Fin 3 → YoungDiagram) : Prop :=
  (∀ a, (∀ b, ¬X.Adjacent a b) → L a = ⊥) ∧ ∀ a b, X.Adjacent a b → L b = (L a).transpose

variable {X}

/-- The class `∑_e |λ_e| [C_e]` of a labelling, `λ_e` being the partition at the source of `e`.

See more: moop-gromov-witten-donaldson p.25
See more: akmv-topological-vertex p.18 -/
def labellingClass (S : X.SourceChoice) (L : Fin X.numTriangles × Fin 3 → YoungDiagram) :
    ℤ × ℤ →₀ ℤ :=
  ∑ᶠ e ∈ S.sides, (L e.source).card • curveClass e

/-- The factor `(-1)^((n_e+1)|λ_e|) q^(-n_e κ(λ_e)/2)` of an interior side, `q^(1/2)` being the
variable and `n_e` the framing integer. -/
def sideFactor (L : Fin X.numTriangles × Fin 3 → YoungDiagram) (e : X.InteriorSide) : RatFunc ℚ :=
  (-1) ^ ((e.framing + 1) * (L e.source).card) *
    RatFunc.X ^ (-e.framing * (L e.source).kappa)

/-- The factor of a triangle: the vertex in the crystal variable at the partitions on its sides,
counterclockwise from the first vertex. -/
def triangleFactor (L : Fin X.numTriangles × Fin 3 → YoungDiagram) (σ : Fin X.numTriangles) :
    RatFunc ℚ :=
  crystalVertex (L (σ, 0)) (L (σ, 1)) (L (σ, 2))

/-- The coefficient of `Q^β` in the **glued topological vertices** `Z_top`: the sum, over the
partitions `λ_e` on the interior sides with `∑ |λ_e| [C_e] = β`, of
`∏_e (-1)^((n_e+1)|λ_e|) q^(-n_e κ(λ_e)/2)` times the product over the triangles of the vertices
at the partitions of their sides in counterclockwise order: `λ_e` where the triangle is the source
of `e`, its transpose where it is the target, the empty partition on any other side.

See more: moop-gromov-witten-donaldson p.25
See more: akmv-topological-vertex p.18
See more: akmv-topological-vertex p.15
Convention: the vertices are in the crystal variable, prefactor q^(-(κ_λ+κ_ν)/2) at q^(-ν-ρ), and q^(-n_e κ/2) keeps its sign in it. It equals p.18's sum in C(q): ∧ has v₂∧v₁ = 1 on counterclockwise legs (p.15), so its n is -n_e, and q ↦ 1/q fixes the sum (tested for every X; ℙ² gives p.38's formula). -/
def gluingCoeff (S : X.SourceChoice) (β : ℤ × ℤ →₀ ℤ) : RatFunc ℚ :=
  ∑ᶠ L ∈ {L | X.IsGluingLabelling L ∧ labellingClass S L = β},
    (∏ᶠ e ∈ S.sides, sideFactor L e) * ∏ σ, triangleFactor L σ

end ToricTriangulation

/-- The coefficient of `Q^β` in the **exponential of connected series**
`exp (∑_{β ≠ 0} ∑_g N g β u^(2g-2) Q^β)`: the sum over finite lists of non-zero classes with sum
`β` of the products of their genus series, each divided by the factorial of the length.

See more: moop-gromov-witten-donaldson p.25
See more: standard textbooks
Convention: it is meant for families supported in a monoid in which a class has finitely many decompositions, where the sum is finite; where infinitely many lists give non-zero terms the value is 0. -/
def exponentialCoeff {A : Type*} [AddCommMonoid A] (N : ℕ → A → ℚ) (β : A) : LaurentSeries ℚ :=
  ∑ᶠ l ∈ {l : List A | (0 : A) ∉ l ∧ l.sum = β},
    HahnSeries.C ((l.length.factorial : ℚ)⁻¹) * (l.map fun γ => genusSeries (N · γ)).prod

/-- The series `exp (iu/2)`. -/
def halfPhase : PowerSeries ℂ :=
  PowerSeries.rescale (Complex.I / 2) (PowerSeries.exp ℂ)

/-- The substitution of `exp (iu/2)` in a polynomial is injective. -/
theorem eval₂_halfPhase_ne_zero {p : Polynomial ℚ} (hp : p ≠ 0) :
    p.eval₂ (algebraMap ℚ (PowerSeries ℂ)) halfPhase ≠ 0 := by
  obtain ⟨r, hr, hr1⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 1
  rw [hr, Polynomial.eval₂_mul, Polynomial.eval₂_pow]
  refine mul_ne_zero (pow_ne_zero _ fun h => ?_) fun h => hr1 ?_
  · have h1 := congrArg (PowerSeries.coeff 1) h
    simp [halfPhase, PowerSeries.coeff_exp] at h1
  · have h0 := congrArg (PowerSeries.constantCoeff (R := ℂ)) h
    rw [Polynomial.hom_eval₂, map_zero,
      RingHom.ext_rat (PowerSeries.constantCoeff.comp (algebraMap ℚ (PowerSeries ℂ)))
        (algebraMap ℚ ℂ)] at h0
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    refine (algebraMap ℚ ℂ).injective ?_
    have hc : PowerSeries.constantCoeff halfPhase = algebraMap ℚ ℂ 1 := by
      rw [halfPhase, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
        PowerSeries.coeff_exp]
      simp
    rwa [map_zero, ← Polynomial.eval₂_at_apply, ← hc]

/-- **The substitution `q = e^{iu}`**: a rational function of `q^(1/2)` as a Laurent series in
`u`.

See more: lllz-mathematical-theory-topological p.7
See more: standard textbooks
Convention: `q^(1/2) = e^(iu/2)`. -/
def phaseExpansion : RatFunc ℚ →+* LaurentSeries ℂ :=
  RatFunc.liftRingHom
    ((HahnSeries.ofPowerSeries ℤ ℂ).comp
      (Polynomial.eval₂RingHom (algebraMap ℚ (PowerSeries ℂ)) halfPhase)) fun p hp => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, RingHom.comp_apply,
      Polynomial.coe_eval₂RingHom]
    exact fun h => eval₂_halfPhase_ne_zero (nonZeroDivisors.ne_zero hp)
      (HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm))

end GromovWitten
