/-
Open Gromov–Witten invariants of a torus-knot brane in the resolved conifold, by localisation.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane.Disc
import Canon.Lemmas.FurtherNotions.FixedLocus.Parameters
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Open Gromov–Witten invariants of torus-knot branes

The resolved conifold `O(-1) ⊕ O(-1) → ℙ¹` carries for coprime positive `P`, `Q` the action of a
circle with weights `-(P+Q), P, Q` at the fixed point `p₀` and `P+Q, -Q, -P` at `p₁`, and the
brane of the torus knot is invariant under it.  A fixed map of a bordered curve consists of `n`
discs of given windings, attached at `p₀`, and a closed fixed map, whose graph is bipartite: the
vertices are contracted curves at `p₀` or `p₁` and the edges are covers of the base line.  An
invariant is the sum of the contributions of these graphs and their discs.

The graphs are summed with labelled vertices and edges, divided by the numbers of labellings;
this is the sum over isomorphism classes divided by the orders of the automorphism groups.

## Main definitions

* `GromovWitten.TorusKnotBrane.tangentWeights`: the weights at the fixed points.
* `GromovWitten.TorusKnotBrane.diskFactor`: the contribution `D(μ)` of a disc.
* `GromovWitten.TorusKnotBrane.fixedIntegral`: the integral over the fixed maps.
* `GromovWitten.TorusKnotBrane.fixedPointInvariant`: the closed invariants.
* `GromovWitten.TorusKnotBrane.openInvariant`: the open invariants.
* `GromovWitten.TorusKnotBrane.openPotential`: their generating series.
-/

noncomputable section

namespace GromovWitten.TorusKnotBrane

open Finset FurtherNotions

/-- The three weights of the circle on the tangent space at the fixed point `p₀` (`α = 0`) or
`p₁` (`α = 1`): along the base line, then along the two line bundles. The circle acts on the
resolved conifold, and on its toric charts at these points with these weights
(`GromovWitten.TorusKnotBrane.exists_smul_chartMap_eq`).

See more: fang-zong-topological-recursion-conifold p.9
See more: fang-zong-topological-recursion-conifold p.8
Convention: the equivariant parameter is `1`, the value at which the page compares the invariants with the curve. -/
def tangentWeights (P Q : ℕ) (α : Fin 2) : Fin 3 → ℚ :=
  if α = 0 then ![-((P : ℚ) + Q), P, Q] else ![(P : ℚ) + Q, -Q, -P]

/-- The disc factor `D(μ) = (-1)^((P+Q)μ-1) ∏_{m=1}^{Qμ-1} (Pμ + m) / (Qμ)!`. It is the part of the
disc of winding `μ` in the integral over the fixed maps, divided by `μ`
(`GromovWitten.TorusKnotBrane.discClass_one_div`).

See more: fang-zong-topological-recursion-conifold p.16
Convention: meant for `μ ≥ 1`. -/
def diskFactor (P Q μ : ℕ) : ℚ :=
  (-1) ^ ((P + Q) * μ - 1) * (∏ m ∈ Icc 1 (Q * μ - 1), ((P * μ + m : ℕ) : ℚ)) /
    (Q * μ).factorial

/-- The bipartite graph with an edge between the two ends of each line. -/
def incidenceGraph {a b e : ℕ} (ends : Fin e → Fin a × Fin b) : SimpleGraph (Fin a ⊕ Fin b) :=
  SimpleGraph.fromRel fun u v => ∃ i, u = Sum.inl (ends i).1 ∧ v = Sum.inr (ends i).2

/-- A numbered graph of a fixed map of a bordered curve of genus `g` and degree `d` with `n` discs,
its interior marked points left out: `a` vertices at `p₀` and `b` at `p₁` with their genera, `e`
edges, each joining a vertex at `p₀` to one at `p₁` with a positive degree, and for each disc the
vertex to which it is attached, at `p₀` as all discs are.  The graph is connected, the degrees add
up to `d`, and the genera of the vertices and the loops of the graph add up to `g`.  Every fixed map
is put together along such a graph (`GromovWitten.FixedMaps.exists_isAssembly_hasNumbering`).
Conversely, along every such graph with an edge, given stable curves at the vertices and one sphere
for every edge are put together to a map (`GromovWitten.FixedMaps.exists_isAssembly`).  Two graphs
that give isomorphic maps differ by their numbers
(`GromovWitten.FixedMaps.NumberedGraph.mem_range_renumber_iff`).

See more: standard textbooks
See more: fang-zong-topological-recursion-conifold p.9
See more: fang-zong-topological-recursion-conifold p.16
Convention: the `n` legs are the discs, which all meet `p₀`; interior marked points may lie at either fixed point and are put on the vertices of a graph afterwards; vertices and edges are numbered, an isomorphism class being an orbit of the renumberings; in degree `0` the graph is one vertex and no edge. -/
structure FixedGraph (g d n a b e : ℕ) where
  /-- The genera of the vertices, those at `p₀` to the left. -/
  genus : Fin a ⊕ Fin b → Fin (g + 1)
  /-- The end at `p₀` and the end at `p₁` of an edge. -/
  ends : Fin e → Fin a × Fin b
  /-- The degree of an edge. -/
  degree : Fin e → Fin (d + 1)
  /-- The vertex to which a disc is attached. -/
  leg : Fin n → Fin a
  /-- The graph is connected. -/
  connected : (incidenceGraph ends).Connected
  /-- The degrees are positive. -/
  degree_pos : ∀ i, 0 < (degree i : ℕ)
  /-- The degrees add up to `d`. -/
  degree_sum : ∑ i, (degree i : ℕ) = d
  /-- The genera of the vertices and the first Betti number add up to `g`. -/
  genus_eq : (∑ v, (genus v : ℕ)) + e + 1 = g + a + b

variable {g d n a b e : ℕ}

/-- There are finitely many graphs of each shape. -/
instance : Fintype (FixedGraph g d n a b e) :=
  Fintype.ofInjective (fun Γ => (Γ.genus, Γ.ends, Γ.degree, Γ.leg)) fun Γ Δ h => by
    cases Γ; cases Δ; simp_all

/-- The fixed point of a vertex. -/
def vertexPlace {a b : ℕ} (v : Fin a ⊕ Fin b) : Fin 2 :=
  Sum.elim (fun _ => 0) (fun _ => 1) v

/-- The sum over the isomorphism classes of graphs, each divided by the order of its automorphism
group: the sum over the numbered graphs, divided by the numbers of their renumberings. -/
def sumFixedGraph {K : Type*} [Field K] (g d n : ℕ)
    (f : ∀ {a b e : ℕ}, FixedGraph g d n a b e → K) : K :=
  ∑ e ∈ range (d + 1), ∑ a ∈ range (e + 2), ∑ b ∈ range (e + 2),
    (∑ Γ : FixedGraph g d n a b e, f Γ) / ((a.factorial * b.factorial * e.factorial : ℕ) : K)

/-- The Euler class of the obstructions of the disc of winding `μ`, over that of the moving part of
its deformations.  The circle acts on both as real representations, whose Euler classes have a sign
only once the space of maps is oriented.  The first factor is the sign that p.16 gives to a disc. -/
def discClass (P Q μ : ℕ) (v : ℂ) : ℂ :=
  (-1) ^ ((P + Q) * μ - 1) * movingEuler (discH1 P Q 1 μ).ρ (v / μ) /
    movingEuler (discH0 P Q 1 μ).ρ (v / μ)

/-- The integral over the locus of the fixed maps with a numbered graph and discs of windings `μ`,
for the equivariant parameter `v`; the marked points on a vertex have the powers `c` of their
cotangent line classes.  A disc of winding `μ` has `μ` automorphisms. -/
def FixedGraph.integral (P Q : ℕ) (v : ℂ) (μ : Fin n → ℕ) (Γ : FixedGraph g d n a b e)
    (c : Fin a ⊕ Fin b → List ℕ) : ℂ :=
  let u := fun i => finSumFinEquiv.symm i
  (∏ j, discClass P Q (μ j) v / μ j) * FixedLocus.integral (fun i => Γ.genus (u i))
    (fun i t => tangentWeights P Q (vertexPlace (u i)) t * v)
    (fun j s => (finSumFinEquiv (bif s then .inr (Γ.ends j).2 else .inl (Γ.ends j).1), 0))
    (fun _ => ![2, -1, -1]) (fun j => Γ.degree j) (fun i => c (u i))
    fun i => ((List.finRange n).filter fun j => .inl (Γ.leg j) = u i).map fun j => v / μ j

/-- The **equivariant integral over the fixed maps** of bordered curves of genus `g` and degree `d`
with boundary windings `μ`: the integral of `∏ ψ_i^(c_i) ev_i^* γ_i` over the stable maps to the
resolved conifold and the brane of the `(P, Q)` torus knot that the circle fixes, against the Euler
class of the virtual normal bundle of their space, for the equivariant parameter `v`.  A fixed map
consists of the discs `t ↦ (t^(Qμ_j), t^(Pμ_j), 0)`, with their boundary on the brane, joined at
`p₀` to a closed fixed map, which carries the marked points.  The fixed maps with one graph form a
product of spaces of stable curves, up to a finite group, and their space is the union of these.
A disc enters its virtual normal bundle with the moving parts of `discH0` and `discH1`.  The space
itself is constructed, and the integral over it is proved to be this number
(`GromovWitten.FixedMaps.fixedIntegral_eq_borderedIntegral`).  For discs without a closed part see
`GromovWitten.FixedMaps.openInvariant_eq_locusIntegral`, at the parameter `1`.

See more: fang-zong-topological-recursion-conifold p.16
See more: dsv-large-n-duality p.46
See more: dsv-large-n-duality p.47
Convention: the space of bordered maps enters by its fixed part, one product of spaces of stable curves for each graph; its orientation, open on dsv p.46, gives a disc the sign of `D(μ)`; the parameter is a number `v ≠ 0`; a class is given by its restrictions to `p₀`, `p₁`; meant for positive windings. -/
def fixedIntegral (P Q g d : ℕ) (v : ℂ) {n : ℕ} (μ : Fin n → ℕ) (γ : List (ℕ × (Fin 2 → ℂ))) : ℂ :=
  sumFixedGraph g d n fun {a b _} Γ => ∑ mark : Fin γ.length → Fin a ⊕ Fin b,
    (∏ k, (γ.get k).2 (vertexPlace (mark k))) * Γ.integral P Q v μ fun u =>
      ((List.finRange γ.length).filter fun k => mark k = u).map fun k => (γ.get k).1

/-- The **equivariant descendant Gromov–Witten invariant** `⟨τ_(c₁)(γ₁) ⋯ τ_(c_m)(γ_m)⟩` of genus
`g` and degree `d` of the resolved conifold, for the circle of the `(P, Q)` brane: the integral of
`∏ ψ_i^(c_i) ev_i^* γ_i` over the fixed loci against the virtual normal bundle.  It is proved to be
the integral over the virtual class of the space of the fixed maps
(`GromovWitten.FixedMaps.fixedPointInvariant_eq_integral`).  The equivariant parameter is `v`, and a
class `γ` is given by its restrictions to `p₀` and `p₁`, its coordinates in the canonical basis.

See more: fang-zong-topological-recursion-conifold p.9
See more: fang-zong-topological-recursion-conifold p.16
See more: Graber–Pandharipande, Localization of virtual classes (1999), §4
Convention: the equivariant parameter is a number `v ≠ 0`; a class is given by its two restrictions. -/
def fixedPointInvariant (P Q g d : ℕ) (v : ℂ) (γ : List (ℕ × (Fin 2 → ℂ))) : ℂ :=
  fixedIntegral P Q g d v ![] γ

/-- The integral over a fixed locus lies in every field in which the weights lie. -/
theorem fixedLocus_integral_mem {S : Subfield ℂ} {V E : ℕ} (g : Fin V → ℕ) {w : Fin V → Fin 3 → ℂ}
    (ends : Fin E → Bool → Fin V × Fin 3) (l : Fin E → Fin 3 → ℤ) (d : Fin E → ℕ)
    (a : Fin V → List ℕ) {x : Fin V → List ℂ} (hw : ∀ i t, w i t ∈ S) (hx : ∀ i, ∀ y ∈ x i, y ∈ S) :
    FixedLocus.integral g w ends l d a x ∈ S := by
  obtain ⟨y, hy⟩ := FixedLocus.exists_map_eq_integral (K := S) g (fun i t => ⟨w i t, hw i t⟩) ends l
    d a fun i => (x i).attachWith (· ∈ S) (hx i)
  exact (hy S.subtype).trans (congrArg _ (funext fun i => List.attachWith_map_subtype_val _)) ▸ y.2

/-- The integral over the fixed maps lies in every field with the parameter and the classes. -/
theorem fixedIntegral_mem {S : Subfield ℂ} (P Q g d : ℕ) {v : ℂ} (hv : v ∈ S) {n : ℕ}
    (μ : Fin n → ℕ) {γ : List (ℕ × (Fin 2 → ℂ))} (hγ : ∀ x ∈ γ, ∀ α, x.2 α ∈ S) :
    fixedIntegral P Q g d v μ γ ∈ S := by
  have hE {V : Type} [AddCommMonoid V] [Module ℝ V] (ρ : Representation ℝ Circle V) {w : ℂ}
      (hw : w ∈ S) : movingEuler ρ w ∈ S :=
    finprod_induction (· ∈ S) S.one_mem (fun _ _ => S.mul_mem) fun i => by aesop
  simp only [fixedIntegral, sumFixedGraph, FixedGraph.integral, discClass]
  refine sum_mem fun e _ => sum_mem fun a _ => sum_mem fun b _ => div_mem (sum_mem fun Γ _ =>
    sum_mem fun m _ => mul_mem (prod_mem fun k _ => hγ _ (List.get_mem _ _) _) (mul_mem
      (prod_mem fun j _ => ?_) (fixedLocus_integral_mem _ _ _ _ _ ?_ ?_))) (natCast_mem S _)
  all_goals aesop

/-- **The integral is rational** at the parameter `1`, as all weights are. -/
theorem existsUnique_ratCast_eq_fixedIntegral (P Q g d : ℕ) {n : ℕ} (μ : Fin n → ℕ)
    (γ : List (Fin 2 → ℚ)) : ∃! r : ℚ,
      (r : ℂ) = fixedIntegral P Q g d 1 μ (γ.map fun c => (0, fun α => (c α : ℂ))) := by
  obtain ⟨r, hr⟩ := fixedIntegral_mem (S := (Rat.castHom ℂ).fieldRange) P Q g d (one_mem _) μ
    (γ := γ.map fun c => (0, fun α => (c α : ℂ))) (by simp)
  exact ⟨r, hr, fun s hs => Rat.cast_injective (hs.trans hr.symm)⟩

/-- The **open Gromov–Witten invariant** `⟨γ₁, …, γ_ℓ⟩` of the resolved conifold `X` and the brane
`L` of the `(P, Q)` torus knot in genus `g` and degree `d` with boundary windings `μ`: the integral
of the classes over the virtual class of the space `F` of the stable maps `(Σ, ∂Σ) → (X, L)` that
the circle fixes, divided by the Euler class of the virtual normal bundle of `F`.  It is proved to
be this integral over `F` for the two classes that the deformations of these maps give
(`GromovWitten.FixedMaps.openInvariant_eq_of_isFixedPartClass`): the first is the Euler class of the
part of `H¹(Σ, ∂Σ; u^*TX, u^*TL)` that the circle fixes, the second that of the part of
`H⁰ + Def Σ - H¹ - Aut Σ` that it moves.  This is how p.16 of Fang and Zong defines the invariant:
the space of all bordered maps is not compact, and its virtual class does not enter.  For `d > 0`
the closed parts of the maps make `F` a closed subspace of the space of stable maps
(`GromovWitten.FixedMaps.isClosedEmbedding_closedPart`).

The space of the maps of bordered curves is not constructed here, nor is its virtual class.  The
fixed maps and their virtual normal bundle are described by graphs, as by Graber and Pandharipande
for closed curves and by Diaconescu, Shende and Vafa for the discs.  That the space of maps has this
fixed part and this normal bundle is cited and not proved.  What is proved is the formula of Fang
and Zong by which a disc is an insertion at a marked point, for all genera, degrees and classes and
any number of discs (`RefinedNotions.TorusKnotBrane.exists_fixedIntegral_cons`).

See more: fang-zong-topological-recursion-conifold p.16
See more: dsv-large-n-duality p.46
Convention: the space of maps enters by its fixed part, given by graphs; its orientation, open on dsv p.46, gives a disc the sign of `D(μ)`; parameter `1`, so rational; a class is given by its restrictions to `p₀`, `p₁`; a disc alone has `D(μ)/μ`, as on p.17 (p.27: no `1/μ`); for `n ≥ 1`, positive windings. -/
def openInvariant (P Q g d : ℕ) {n : ℕ} (μ : Fin n → ℕ) (γ : List (Fin 2 → ℚ) := []) : ℚ :=
  (existsUnique_ratCast_eq_fixedIntegral P Q g d μ γ).choose

/-- The **open potential** `F_(g,n)` of the brane at the class `τ₀ 1 + τ₁ H`: the series in
`X₁, …, X_n` whose coefficient at positive windings `μ` is
`∑_d 𝔔^d ∑_ℓ ⟨(τ₀ 1 + τ₁ H)^ℓ⟩_(g,d,μ) / ℓ!`, with the Novikov variable `𝔔` and series in `τ₀` and
`τ₁`; `H` restricts to `0` at `p₀` and to `P + Q` at `p₁`.  For numbers `τ₀` and `τ₁` the terms of
order `ℓ` of its coefficients add up to `⟨(τ₀ 1 + τ₁ H)^ℓ⟩ / ℓ!`
(`GromovWitten.TorusKnotBrane.openInvariant_smul_add_smul_div_factorial`).  Only finitely many
degrees `d` occur for each `μ`, so `𝔔` may be set to `1`
(`GromovWitten.TorusKnotBrane.exists_polynomial_eq_coeff_openPotential`,
`GromovWitten.TorusKnotBrane.exists_polynomial_openPotential`).

See more: fang-zong-topological-recursion-conifold p.17
See more: fang-zong-topological-recursion-conifold p.9
See more: fang-zong-topological-recursion-conifold p.10
Convention: the sum over the degrees is kept formal, in the Novikov variable `𝔔`, and taken where the series converge; a coefficient in the `X_j` is a polynomial in `𝔔`, the page's sum its value at `1`; the power is expanded; `H` is `0` at `p₀`, `P+Q` at `p₁` (p.9); equivariant parameter `1`; meant for `n ≥ 1`. -/
def openPotential (P Q g n : ℕ) :
    MvPowerSeries (Fin n) (PowerSeries (MvPowerSeries (Fin 2) ℚ)) := fun μ =>
  PowerSeries.mk fun d l =>
    if ∀ j, 0 < μ j then
      openInvariant P Q g d μ
        (List.replicate (l 0) 1 ++ List.replicate (l 1) ![0, (P : ℚ) + Q]) /
          (((l 0).factorial * (l 1).factorial : ℕ) : ℚ)
    else 0

end GromovWitten.TorusKnotBrane
