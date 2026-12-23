/-
Equivariant Gromov-Witten invariants of smooth toric Calabi-Yau threefolds.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricThreefold
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Transfer
import Canon.Lemmas.FurtherNotions.FixedLocus.Parameters
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Relation
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Gromov-Witten invariants of toric Calabi-Yau threefolds

The two-dimensional torus that fixes the volume form of such a threefold acts on the moduli of
stable maps. The equivariant invariants are integrals over the locus of the fixed maps, which is
compact, against the Euler class of its virtual normal bundle. The fixed maps are sorted by graphs.
Those with one graph form a product of moduli of stable curves, up to a finite group.

## Main definitions

* `GromovWitten.EquivariantField`: the field `ℚ(s₁, s₂)`.
* `GromovWitten.ToricTriangulation.tangentWeight`: the weights at a fixed point.
* `GromovWitten.ToricTriangulation.LocalizationGraph`: a decorated graph.
* `GromovWitten.ToricTriangulation.fixedIntegral`: the integral over the fixed maps, for complex
  values of the parameters of the three-torus.
* `GromovWitten.ToricTriangulation.descendantInvariant`: the invariants with marked points,
  powers of cotangent classes and insertions.
* `GromovWitten.ToricTriangulation.gwInvariant`: the primary invariants, `N_(g,β)` without marked
  points.
-/

noncomputable section

namespace GromovWitten

/-- The field `ℚ(s₁, s₂)` of the two equivariant parameters of the torus that fixes the volume
form: the fractions of the ring of polynomials in `s₁` and `s₂`. A homomorphism to a field of
characteristic zero is given by the values of `s₁` and `s₂`, any two algebraically independent
elements (`GromovWitten.exists_equivariantField_equiv`). It is the field of fractions of the
equivariant cohomology of a point for a torus of rank two
(`GromovWitten.exists_cohomologyRing_algHom_equivariantField`).

See more: moop-gromov-witten-donaldson p.25
See more: lllz-mathematical-theory-topological p.13
See more: lllz-mathematical-theory-topological p.50 -/
abbrev EquivariantField : Type :=
  FractionRing (MvPolynomial (Fin 2) ℚ)

/-- The parameter `s₁` for `i = 0` and `s₂` for `i = 1`. -/
def equivariantParameter (i : Fin 2) : EquivariantField :=
  algebraMap (MvPolynomial (Fin 2) ℚ) EquivariantField (MvPolynomial.X i)

namespace ToricTriangulation

open Finset FurtherNotions

variable (X : ToricTriangulation)

/-- The weight of the two-torus on the tangent line of the invariant curve of the side `i` at the
fixed point of a triangle: for the side from `p` to `p'` the linear form `v ↦ det (p' - p, v)`.
The weight takes the value one on `r - p`, `r` the third vertex, and zero along the side.  It is the
character by which the torus acts on this line in the space of the threefold:
`GromovWitten.ToricTriangulation.exists_smul_chartMap_tangentWeight`.  It belongs to the coordinate
of the line in the affine chart around the fixed point:
`GromovWitten.ToricTriangulation.exists_coordinates_tangentWeight`.

See more: lllz-mathematical-theory-topological p.14
See more: moop-gromov-witten-donaldson p.25
Convention: the cocharacters of the two-torus are the height-zero lattice ℤ², on which a weight is the restriction of the dual functional of the third vertex; s₁, s₂ are the coordinates. -/
def tangentWeight (σ : Fin X.numTriangles) (i : Fin 3) : EquivariantField :=
  ((X.vertex σ (i + 1) - X.vertex σ i).1 : EquivariantField) * equivariantParameter 1 -
    ((X.vertex σ (i + 1) - X.vertex σ i).2 : EquivariantField) * equivariantParameter 0

/-- The weight of the three-torus of the threefold on the tangent line of the invariant curve of the
side `i` at a fixed point, for the values `u` of its parameters.  At a ray of the cone it is one if
the ray is opposite to the side, and zero otherwise.  The torus that fixes the volume form has the
parameters `(s₁, s₂, 0)`, and there this is `tangentWeight`. -/
def torusWeight {K : Type*} [CommRing K] (u : Fin 3 → K) (σ : Fin X.numTriangles) (i : Fin 3) : K :=
  !![((X.vertex σ i).1 : K), (X.vertex σ i).2, 1;
    (X.vertex σ (i + 1)).1, (X.vertex σ (i + 1)).2, 1;
    u 0, u 1, u 2].det

/-- Homomorphisms carry weights to weights. -/
theorem map_torusWeight {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) (u : Fin 3 → K)
    (σ : Fin X.numTriangles) (i : Fin 3) :
    φ (X.torusWeight u σ i) = X.torusWeight (φ ∘ u) σ i := by
  simp [torusWeight, Matrix.det_fin_three]

/-- A **decorated localisation graph**: numbered vertices, each with a fixed point and a genus,
and numbered edges with a chosen first end, each with a positive degree and, at both ends, a
vertex and an axis there, the two axes being one interior side. The graph is connected and every
vertex is on an edge. It does not carry the marked points of a map, which `fixedIntegral` puts on
its vertices in every way. The invariants of non-zero classes are sums over these graphs
(`GromovWitten.ToricTriangulation.descendantInvariant_eq`). Up to isomorphism and with marked points
on their vertices the graphs are exactly the connected components of the space of the stable maps of
a non-zero class that the torus fixes (`GromovWitten.ToricMaps.exists_component_localizationGraph`),
which are the source's graphs, and the sum over them is the integral over this space
(`GromovWitten.ToricMaps.fixedIntegral_eq_integral`).

See more: Graber–Pandharipande, Localization of virtual classes (1999), §4
Convention: vertices and edges are numbered and edges oriented, an isomorphism class being an orbit of the renumberings; a graph has an edge, the loci of constant maps being counted apart; marked points are no part of a graph, but lie on its vertices in every way where maps are counted. -/
structure LocalizationGraph where
  /-- The number of vertices. -/
  numVertices : ℕ
  /-- The number of edges. -/
  numEdges : ℕ
  /-- The fixed point of a vertex. -/
  place : Fin numVertices → Fin X.numTriangles
  /-- The genus of a vertex. -/
  genus : Fin numVertices → ℕ
  /-- The vertex at each end of an edge, the end `false` first. -/
  endVertex : Fin numEdges → Bool → Fin numVertices
  /-- The axis at each end of an edge. -/
  endAxis : Fin numEdges → Bool → Fin 3
  /-- The degree of an edge over its line. -/
  degree : Fin numEdges → ℕ
  degree_pos : ∀ e, 0 < degree e
  adjacent : ∀ e, X.Adjacent (place (endVertex e false), endAxis e false)
    (place (endVertex e true), endAxis e true)
  connected : ∀ v w, Relation.EqvGen
    (fun a b => ∃ e, endVertex e false = a ∧ endVertex e true = b) v w
  exists_edge : ∀ v, ∃ e b, endVertex e b = v
  numEdges_pos : 0 < numEdges

namespace LocalizationGraph

variable {X} (Γ : X.LocalizationGraph)

/-- The interior side of an edge, from its first end. -/
def side (e : Fin Γ.numEdges) : X.InteriorSide :=
  ⟨((Γ.place (Γ.endVertex e false), Γ.endAxis e false),
    (Γ.place (Γ.endVertex e true), Γ.endAxis e true)), Γ.adjacent e⟩

/-- The curve class of a graph. -/
def curveClass : ℤ × ℤ →₀ ℤ :=
  ∑ e, Γ.degree e • ToricTriangulation.curveClass (Γ.side e)

/-- The genus of the fixed maps of a graph: the genera and the first Betti number. -/
def totalGenus : ℕ :=
  (∑ v, Γ.genus v) + Γ.numEdges + 1 - Γ.numVertices

/-- The integral over the locus of the fixed maps with a numbered graph, over the number of its
numberings. The torus acts on the tangent spaces of the threefold with the weights `w`, and the
marked points on a vertex have the powers `a` of their cotangent line classes. -/
def fixedIntegral (w : Fin X.numTriangles → Fin 3 → ℂ) (a : Fin Γ.numVertices → List ℕ) : ℂ :=
  FixedLocus.integral Γ.genus (fun v => w (Γ.place v))
    (fun e b => (Γ.endVertex e b, Γ.endAxis e b))
    (fun e i => ![2, (Γ.side e).normalDegree.1, (Γ.side e).normalDegree.2]
      (i - Γ.endAxis e false)) Γ.degree a /
    (Γ.numVertices.factorial * Γ.numEdges.factorial * 2 ^ Γ.numEdges : ℕ)

/-- The integrals for all values of the parameters come from one function of them. -/
theorem exists_map_eq_fixedIntegral {K : Type*} [Field K] [Algebra ℚ K]
    (w : Fin X.numTriangles → Fin 3 → K) (a : Fin Γ.numVertices → List ℕ) :
    ∃ x : K, ∀ φ : K →+* ℂ, φ x = Γ.fixedIntegral (fun σ i => φ (w σ i)) a := by
  obtain ⟨x, hx⟩ := FixedLocus.exists_map_eq_integral Γ.genus (fun v => w (Γ.place v))
    (fun e b => (Γ.endVertex e b, Γ.endAxis e b))
    (fun e i => ![2, (Γ.side e).normalDegree.1, (Γ.side e).normalDegree.2]
      (i - Γ.endAxis e false)) Γ.degree a
  exact ⟨x / (Γ.numVertices.factorial * Γ.numEdges.factorial * 2 ^ Γ.numEdges : ℕ), fun φ => by
    rw [map_div₀, hx, map_natCast]; rfl⟩

end LocalizationGraph

/-- The **equivariant integral over the fixed maps** of genus `g` and class `β` with `n` marked
points: the integral of `∏ ψ_j^(a_j) ev_j^* γ_j` over the locus of the stable maps that the torus of
the threefold fixes, against the Euler class of the virtual normal bundle of this locus, for the
values `u` of the equivariant parameters. That the sum over graphs below is this integral is proved
for every triangulation and all generic values
(`GromovWitten.ToricMaps.fixedIntegral_eq_integral`): there the space of the fixed maps is
constructed, and the deformations of the maps give its virtual class and its virtual normal bundle.

The maps of class `0` are constant; otherwise each marked point lies on any vertex of the graph of
the map. For the resolved conifold without marked points the value is also the integral over the
virtual class of the space of all stable maps to the zero section
(`GromovWitten.FixedMaps.virtualIntegral_eq_integral`).

See more: fang-zong-topological-recursion-conifold p.9
See more: Graber–Pandharipande, Localization of virtual classes (1999), §4
Convention: the parameters of the torus have complex values, at which no denominator is 0 (else x/0 = 0); a localised class is its restrictions to the fixed points; GP's graphs give the fixed loci; domains are connected; where there is no stable map the value is 0. -/
def fixedIntegral (u : Fin 3 → ℂ) (g : ℕ) (β : ℤ × ℤ →₀ ℤ) {n : ℕ} (a : Fin n → ℕ)
    (γ : Fin n → Fin X.numTriangles → ℂ) : ℂ :=
  if β = 0 then ∑ σ, (∏ j, γ j σ) * FixedLocus.integral (V := 1) (fun _ => g)
    (fun _ => X.torusWeight u σ) ![] ![] ![] fun _ => .ofFn a
  else ∑ᶠ Γ : {Γ : X.LocalizationGraph // Γ.totalGenus = g ∧ Γ.curveClass = β},
    ∑ p : Fin n → Fin Γ.1.numVertices, (∏ j, γ j (Γ.1.place (p j))) *
      Γ.1.fixedIntegral (X.torusWeight u) fun v => ((List.finRange n).filter fun j => p j = v).map a

/-- The integrals for all values of the parameters come from one element of the field of the
parameters. -/
theorem existsUnique_map_eq_fixedIntegral {K : Type*} [Field K] [Algebra ℚ K]
    [Nonempty (K →+* ℂ)] (u : Fin 3 → K) (g : ℕ) (β : ℤ × ℤ →₀ ℤ) {n : ℕ} (a : Fin n → ℕ)
    (γ : Fin n → Fin X.numTriangles → K) :
    ∃! x : K, ∀ φ : K →+* ℂ, φ x = X.fixedIntegral (φ ∘ u) g β a fun j => φ ∘ γ j := by
  refine existsUnique_of_exists_of_unique ?_ fun x y hx hy =>
    (Classical.arbitrary (K →+* ℂ)).injective ((hx _).trans (hy _).symm)
  have hw (φ : K →+* ℂ) : X.torusWeight (φ ∘ u) = fun σ i => φ (X.torusWeight u σ i) :=
    funext₂ fun σ i => (X.map_torusWeight φ u σ i).symm
  simp only [fixedIntegral, hw]
  split_ifs
  · choose x hx using fun σ => FixedLocus.exists_map_eq_integral (V := 1) (fun _ => g)
      (fun _ => X.torusWeight u σ) ![] ![] ![] fun _ => .ofFn a
    exact ⟨∑ σ, (∏ j, γ j σ) * x σ, fun φ => by simp [hx, map_sum, map_prod]⟩
  · choose x hx using fun (Γ : {Γ : X.LocalizationGraph // Γ.totalGenus = g ∧ Γ.curveClass = β})
      (p : Fin n → Fin Γ.1.numVertices) => Γ.1.exists_map_eq_fixedIntegral (X.torusWeight u)
        fun v => ((List.finRange n).filter fun j => p j = v).map a
    exact ⟨∑ᶠ Γ, ∑ p, (∏ j, γ j (Γ.1.place (p j))) * x Γ p, fun φ =>
      (φ.toAddMonoidHom.map_finsum_of_injective φ.injective _).trans
        (finsum_congr fun Γ => by simp [hx])⟩

/-- There are complex numbers without algebraic relations. -/
instance : Nonempty (EquivariantField →+* ℂ) :=
  have : Countable EquivariantField := Cardinal.mk_le_aleph0_iff.1 <|
    (Cardinal.mk_fractionRing _).trans_le (MvPolynomial.cardinalMk_le_max.trans (by simp))
  CurveField.Descent.nonempty_ringHom_complex EquivariantField

/-- The **equivariant descendant Gromov-Witten invariant** `⟨τ_(a₁)(γ₁) ⋯ τ_(aₙ)(γₙ)⟩_(g,β)` of
genus `g` and class `β` with `n` marked points: the integral of `∏ ψ_j^(a_j) ev_j^* γ_j` over the
locus of the stable maps that the two-torus fixes, against the Euler class of the virtual normal
bundle, which is the definition of the source. This is proved for every triangulation: the locus is
constructed, the deformations of the maps give its virtual class and its virtual normal bundle, and
the invariant is the only element of `ℚ(s₁, s₂)` whose values are the integrals over it
(`GromovWitten.ToricMaps.eq_descendantInvariant_iff`). For the resolved conifold the value at the
weights `P v` and `Q v` of a circle is such an integral as well
(`GromovWitten.FixedMaps.hasValue_descendantInvariant_integral`).

Convention: GP's virtual localisation is the definition, over the fixed loci of the two-torus fixing the volume form; a localised class is its restrictions to the fixed points, any values in ℚ(s₁, s₂); domains are connected; where there is no stable map, as for a class that is not effective, the value is 0. 

The invariant is an element of `ℚ(s₁, s₂)`. An embedding of this field in `ℂ` gives values to the
parameters, and it takes the invariant to the integral at these values. For the resolved conifold
without marked points and the classes `d [ℙ¹]`, `d > 0`, it is also the degree of the Euler class of
the obstruction bundle capped with the virtual fundamental class of Behrend and Fantechi, in the
localised equivariant homology of the space of all stable maps to the zero section
(`GromovWitten.FixedMaps.gwInvariant_eq_degree_cap`).

See more: fang-zong-topological-recursion-conifold p.9
See more: Graber–Pandharipande, Localization of virtual classes (1999), §4 -/
def descendantInvariant (g : ℕ) (β : ℤ × ℤ →₀ ℤ) {n : ℕ} (a : Fin n → ℕ)
    (γ : Fin n → Fin X.numTriangles → EquivariantField) : EquivariantField :=
  (show ∃! x : EquivariantField, ∀ φ : EquivariantField →+* ℂ,
      φ x = X.fixedIntegral (φ ∘ ![equivariantParameter 0, equivariantParameter 1, 0]) g β a
        fun j => φ ∘ γ j
    from X.existsUnique_map_eq_fixedIntegral _ g β a γ).choose

/-- The **primary Gromov-Witten invariant** `⟨γ₁, …, γₙ⟩_(g,β)` of genus `g` and class `β`: the
descendant invariant of the insertions `γⱼ` with every exponent `0`, in `ℚ(s₁, s₂)`. For every
triangulation it is proved to be the integral over the stable maps that the two-torus fixes, against
the Euler class of the virtual normal bundle (`GromovWitten.ToricMaps.eq_gwInvariant_iff`).

Without marked points, the default `n = 0`, it is the invariant `N_(g,β)`, the degree of the virtual
class by localisation for the two-torus that fixes the volume form. For the resolved conifold and
the classes `d [ℙ¹]`, `d > 0`, it is proved to be the degree of the Euler class of the obstruction
bundle capped with the virtual fundamental class of Behrend and Fantechi, in the localised
equivariant homology of the space of the stable maps to the zero section
(`GromovWitten.FixedMaps.gwInvariant_eq_degree_cap`), and these are all the stable maps of the class
(`GromovWitten.bijective_stableMap_conifoldCurve`).

See more: fang-zong-topological-recursion-conifold p.9
See more: akmv-topological-vertex p.33
See more: moop-gromov-witten-donaldson p.25
See more: Graber–Pandharipande, Localization of virtual classes (1999), §4
Convention: `gwInvariant g β` alone is the case n = 0; the virtual localisation formula is the definition, domains being connected and any n, β allowed; where there is no stable map, as in a class that is not effective, the value is 0, the integral over the empty space. -/
def gwInvariant (g : ℕ) (β : ℤ × ℤ →₀ ℤ) (n : ℕ := 0)
    (γ : Fin n → Fin X.numTriangles → EquivariantField := fun _ _ => 1) : EquivariantField :=
  X.descendantInvariant g β (fun _ => 0) γ

end ToricTriangulation

end GromovWitten
