/-
Homomorphisms from a knot group to the symmetric group on three letters and to the dihedral group
of order ten, and finite type invariants: statements.
-/
import Canon.Knot.HomCount
import Canon.Knot.FiniteType
import Canon.Diagram.FoxColouring
import Canon.Diagram.Presents
import Canon.LinkPoly.Jones
import Canon.LinkPoly.Kauffman
import Canon.RingTheory.PowerSeries.ExpExpansion
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Topology.Order.Real

/-!
# Homomorphisms from a knot group to `S₃` and `D₅`, and finite type invariants

For a knot `K` in the 3-sphere and a finite group `G`, let `h_G(K)` be the number of homomorphisms
from the group of `K` to `G`.  For the symmetric group `S₃` and the dihedral group `D₅` of order
ten these numbers count Fox colourings, are functions of the Jones polynomial and of the Kauffman
polynomial, and are pointwise limits of Vassiliev invariants that are read off from the expansions
of these polynomials in powers of `h`, although they are not Vassiliev invariants themselves.

Knots are knots in the unit sphere of `ℝ⁴`; a diagram of a knot is an oriented code `(P, o)`; the
Jones polynomial is a Laurent polynomial in `t ^ (1 / 2)`, expanded at `t = e ^ h`; the Kauffman
polynomial is a Laurent polynomial in `a` whose coefficients are Laurent polynomials in `z`, and
its expansion is the Kauffman polynomial with the parameters `a = i e ^ ((N - 1) h)` and
`z = -i (e ^ h - e ^ (-h))`, which are power series in `h`, for an integer `N`.  Both are taken
as functions on oriented diagrams that have the defining properties of the Kauffman polynomial
with these parameters: the statement says that such a function exists and that all such
functions take the same value on every diagram of a knot.
-/

open scoped Manifold
open Metric LaurentPolynomial

namespace Knot

/-- For a knot `K` in the 3-sphere let `h_G(K)` be the number of homomorphisms to the group `G` from the
fundamental group, at any base point, of the complement of `K`; take for `G` the group `S₃` of
permutations of three letters and the dihedral group `D₅` of order ten.

1. Every knot `K` has a diagram, and for every diagram `(P, o)` of `K` the number `h_{S₃}(K)` is
   the number of Fox colourings of `P` modulo `3` plus `3`, and `h_{D₅}(K)` is the number of Fox
   colourings of `P` modulo `5` plus `5`; constant colourings are counted.
2. The two-variable Kauffman polynomial in `a` and `z` of a knot is well defined: there is a
   function `F` on oriented diagrams with its defining properties, and every function with
   these properties takes the same value as `F` on every diagram of a knot.  Two knots with
   diagrams that have the same Jones polynomial have the same `h_{S₃}`, and two knots with
   diagrams on which `F` takes the same value have the same `h_{D₅}`.
3. Two knots on which every Vassiliev invariant, of any order and with values in any abelian
   group, takes the same value have the same `h_{S₃}` and the same `h_{D₅}`.
4. There is a sequence of real Vassiliev invariants `v n` that comes from the expansion of the
   Jones polynomial at `t = e ^ h` in powers of `h`, in that `v n` takes the same value on two
   knots whose expansions have the same coefficients of `h ^ 0`, ..., `h ^ n`, such that `v n K`
   tends to `h_{S₃}(K)` for every knot `K`.  In the same way, for some integer `N`, the Kauffman
   polynomial of a knot at `a = i e ^ ((N - 1) h)` and `z = -i (e ^ h - e ^ (-h))` is well
   defined: there is a function `Fh` on oriented diagrams, with values in the complex power
   series in `h`, that has its defining properties, and every such function takes the same
   value as `Fh` on every diagram of a knot; and there is a sequence of real Vassiliev
   invariants that comes from the expansion of `Fh` in powers of `h` and tends to `h_{D₅}(K)`
   for every knot `K`.
5. Neither `h_{S₃}` nor `h_{D₅}` is a Vassiliev invariant: every integer Vassiliev invariant
   `v`, of any order, has a knot `K` with `v K ≠ h_{S₃}(K)` and a knot `K` with
   `v K ≠ h_{D₅}(K)`.  (For a commutative group `G` the number `h_G(K)` is the order
   of `G` for every knot `K`, a Vassiliev invariant of order `0`; so this is said of these two
   groups.)

Catalogue: qt-thm-h-s3-and-h-d5-are-determined-by-the-jones-and-kauffman-polyn
Convention: a knot is given by its diagrams `(P, o)`; the Jones polynomial is in `t ^ (1 / 2)`, set to `e ^ (h / 2)`; the Kauffman polynomial and its expansion are the functions on diagrams with its relations, unique on the diagrams of knots, the expansion with the parameters as power series in `h`.
First proved or stated (we believe): Lickorish, Millett (1986), Some evaluations of link polynomials [evaluation behind S_3]; Jones (1989), On a certain value of the Kauffman polynomial [evaluation behind D_5]; Kofman, Rong (2000), Approximating Jones coefficients and other link invariants by Vassiliev invariants [limits, variant]. -/
theorem homCount_perm_three_and_dihedralGroup_five :
    (∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ)),
        (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K) ∧
        ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K →
          K.homCount x (Equiv.Perm (Fin 3)) = P.numFoxColourings 3 + 3 ∧
            K.homCount x (DihedralGroup 5) = P.numFoxColourings 5 + 5) ∧
    (∃ F : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹],
      LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) F ∧
      (∀ F' : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹],
        LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) F' →
        ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (P : Diagram.PD)
          (o : P.Orientation), P.IsDiagramOfSphere o K → F' ⟨P, o⟩ = F ⟨P, o⟩) ∧
      ∀ (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ))
        (x' : ↥(K'.carrierᶜ)) (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation),
        P.IsDiagramOfSphere o K → P'.IsDiagramOfSphere o' K' →
        (LinkPoly.jones P o = LinkPoly.jones P' o' →
          K.homCount x (Equiv.Perm (Fin 3)) = K'.homCount x' (Equiv.Perm (Fin 3))) ∧
        (F ⟨P, o⟩ = F ⟨P', o'⟩ →
          K.homCount x (DihedralGroup 5) = K'.homCount x' (DihedralGroup 5))) ∧
    (∀ (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ))
        (x' : ↥(K'.carrierᶜ)),
        (∀ (A : Type) [AddCommGroup A] (d : ℕ)
          (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A),
          Link.IsVassilievOfOrderLE d v → v K = v K') →
        K.homCount x (Equiv.Perm (Fin 3)) = K'.homCount x' (Equiv.Perm (Fin 3)) ∧
          K.homCount x (DihedralGroup 5) = K'.homCount x' (DihedralGroup 5)) ∧
    (∃ v : ℕ → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℝ,
      (∀ n, ∃ d, Link.IsVassilievOfOrderLE d (v n)) ∧
      (∀ (n : ℕ) (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation),
        P.IsDiagramOfSphere o K → P'.IsDiagramOfSphere o' K' →
        PowerSeries.trunc (n + 1)
            (PowerSeries.rescale (1 / 2 : ℚ) (expSubstB (LinkPoly.jones P o))) =
          PowerSeries.trunc (n + 1)
            (PowerSeries.rescale (1 / 2 : ℚ) (expSubstB (LinkPoly.jones P' o'))) →
        v n K = v n K') ∧
      ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ)),
        Filter.Tendsto (fun n => v n K) Filter.atTop
          (nhds (K.homCount x (Equiv.Perm (Fin 3)) : ℝ))) ∧
    (∃ (N : ℤ) (a : (PowerSeries ℂ)ˣ) (z : PowerSeries ℂ)
        (Fh : (Σ D : Diagram.PD, D.Orientation) → PowerSeries ℂ),
      (a : PowerSeries ℂ) = PowerSeries.C Complex.I *
        PowerSeries.map (algebraMap ℚ ℂ) (expSubstB (T (N - 1))) ∧
      z = -(PowerSeries.C Complex.I *
        PowerSeries.map (algebraMap ℚ ℂ) (expSubstB (T 1 - T (-1)))) ∧
      LinkPoly.IsKauffmanF a z Fh ∧
      (∀ Fh' : (Σ D : Diagram.PD, D.Orientation) → PowerSeries ℂ,
        LinkPoly.IsKauffmanF a z Fh' →
        ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (P : Diagram.PD)
          (o : P.Orientation), P.IsDiagramOfSphere o K → Fh' ⟨P, o⟩ = Fh ⟨P, o⟩) ∧
      ∃ v : ℕ → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℝ,
        (∀ n, ∃ d, Link.IsVassilievOfOrderLE d (v n)) ∧
        (∀ (n : ℕ) (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation),
          P.IsDiagramOfSphere o K → P'.IsDiagramOfSphere o' K' →
          PowerSeries.trunc (n + 1) (Fh ⟨P, o⟩) = PowerSeries.trunc (n + 1) (Fh ⟨P', o'⟩) →
          v n K = v n K') ∧
        ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ)),
          Filter.Tendsto (fun n => v n K) Filter.atTop
            (nhds (K.homCount x (DihedralGroup 5) : ℝ))) ∧
    ∀ (d : ℕ) (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℤ),
      Link.IsVassilievOfOrderLE d v →
      (∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ)),
        v K ≠ K.homCount x (Equiv.Perm (Fin 3))) ∧
      ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ)),
        v K ≠ K.homCount x (DihedralGroup 5) :=
  sorry

end Knot
