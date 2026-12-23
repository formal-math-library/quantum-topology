/-
The cohomology of the parts of the realisation of the identity diagram of a pointed space.
-/
import Canon.Lemmas.Burnside.CubeWeightFiltration
import Canon.Lemmas.Burnside.RealizationContractible

/-!
# The cohomology of the identity diagram of a pointed space on the cube

Let `Y` be a pointed space and consider its identity diagram on the cube category `2^n`.  The
part of its realisation over the two ends of an edge of the cube is contractible, so its
cohomology relative to the base point vanishes.  If the diagram has cofibre sequences, it
follows that the connecting homomorphism of an edge, from the cohomology of the part over the
lower vertex to the cohomology in the next degree of the part over the upper vertex, is
bijective.  The connecting homomorphisms of the edges form a cube of modules whose squares
anticommute; this is the input of the normal form of `CubeSigns`.

## Main definitions

* `Burnside.CubePlus.constCohomology R M y₀ k m s`: the cohomology of degree `k + m` of the
  part of the realisation of the identity diagram over the vertex `s`.
* `Burnside.CubePlus.constConnecting R M y₀ hK k m s t`: the connecting homomorphism from the
  vertex `s` to the vertex `t`.

## Main results

* `Burnside.CubePlus.subsingleton_restrictCohomology_constDiagram_pair`: the cohomology of the
  part over an edge vanishes.
* `Burnside.CubePlus.bijective_constConnecting`, `Burnside.CubePlus.constConnecting_comp`: the
  connecting homomorphisms of the edges are bijective, and the squares anticommute.
-/

universe w v u

open CategoryTheory HomotopyCoherentDiagram Topology AlgebraicTopology

namespace Burnside

namespace CubePlus

open Cube

variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] {n : ℕ}
  {Y : Type w} [TopologicalSpace Y] (y₀ : Y)

/-- **The cohomology of the part of the identity diagram over an edge vanishes.**  For a vertex
`v` whose coordinate `c` is `0` and the vertex `w` with this coordinate changed to `1`, the
part over `{v, w}` of the realisation of the identity diagram of a pointed space is
contractible, so its cohomology relative to the base point is zero. -/
theorem subsingleton_restrictCohomology_constDiagram_pair {v w : Cube n} (c : Fin n)
    (hv : v.vertex c = false) (hw : w.vertex = Function.update v.vertex c true)
    (hS : IsConvex ({v, w} : Set (Cube n))) (q : ℕ) :
    Subsingleton (restrictCohomology R M (constDiagram n Y y₀) {v, w} hS q) := by
  have hwc : w.vertex c = true := by rw [hw, Function.update_self]
  have hvw : v.vertex = Function.update w.vertex c false := by
    rw [hw, Function.update_idem,
      (Function.update_eq_self_iff (f := v.vertex) (a := c) (b := false)).2 hv.symm]
  have key : ∀ (S : Set (Cube n)) (hS' : IsConvex S), {w, v} = S →
      Subsingleton (restrictCohomology R M (constDiagram n Y y₀) S hS' q) := by
    rintro S hS' rfl
    obtain ⟨K, h0, h1, hK⟩ :=
      exists_contraction_restrictHocolim_constDiagram_pair c hwc hvw hS' Y y₀
    exact relativeCohomology.subsingleton_of_basedContraction R M q K h0 h1 hK
  exact key _ hS (Set.pair_comm w v)

variable (hK : HasCofibreSequences (constDiagram n Y y₀))

/-- **The connecting homomorphism of an edge of the identity diagram is bijective.** -/
theorem bijective_vertexConnecting_constDiagram {m : ℕ} {v w : Cube n} (c : Fin n)
    (hv : v.weight = m) (hvc : v.vertex c = false)
    (hw : w.vertex = Function.update v.vertex c true) (q : ℕ) :
    Function.Bijective (vertexConnecting R M hK v w q) := by
  have hw' : w.weight = m + 1 := by
    change CubeSigns.weight w.vertex = m + 1
    rw [hw, CubeSigns.weight_update_true hvc]
    exact congrArg (· + 1) hv
  rw [vertexConnecting_of_isCofibreTriple R M hK (isCofibreTriple_pair hv hw')]
  exact bijective_restrictConnecting_of_subsingleton R M hK _ q
    (subsingleton_restrictCohomology_constDiagram_pair R M y₀ c hvc hw _ q)
    (subsingleton_restrictCohomology_constDiagram_pair R M y₀ c hvc hw _ (q + 1))

/-- The cohomology of degree `k + m` of the part of the realisation of the identity diagram of
a pointed space over the vertex `s` of the cube. -/
abbrev constCohomology (k m : ℕ) (s : Fin n → Bool) : Type (max w v) :=
  restrictCohomology R M (constDiagram n Y y₀) {(⟨s⟩ : Cube n)} (isConvex_singleton ⟨s⟩) (k + m)

/-- The connecting homomorphism of the identity diagram of a pointed space from the vertex `s`
to the vertex `t`, on the cohomology of degree `k + m`. -/
noncomputable def constConnecting (k m : ℕ) (s t : Fin n → Bool) :
    constCohomology R M y₀ k m s →ₗ[R] constCohomology (n := n) R M y₀ k (m + 1) t :=
  vertexConnecting R M hK ⟨s⟩ ⟨t⟩ (k + m)

/-- The connecting homomorphisms of the edges of the identity diagram are bijective. -/
theorem bijective_constConnecting (k m : ℕ) (s : Fin n → Bool) (c : Fin n)
    (hs : CubeSigns.weight s = m) (hc : s c = false) :
    Function.Bijective (constConnecting R M y₀ hK k m s (Function.update s c true)) :=
  bijective_vertexConnecting_constDiagram R M y₀ hK (v := ⟨s⟩) (w := ⟨Function.update s c true⟩)
    c hs hc rfl (k + m)

/-- The two composites of the connecting homomorphisms of the identity diagram around a face
of the cube are opposite. -/
theorem constConnecting_comp (k m : ℕ) (s : Fin n → Bool) (c c' : Fin n)
    (hs : CubeSigns.weight s = m) (hcc : c ≠ c') (hc : s c = false) (hc' : s c' = false) :
    constConnecting R M y₀ hK k (m + 1) (Function.update s c true)
        (Function.update (Function.update s c true) c' true) ∘ₗ
        constConnecting R M y₀ hK k m s (Function.update s c true) =
      -(constConnecting R M y₀ hK k (m + 1) (Function.update s c' true)
        (Function.update (Function.update s c true) c' true) ∘ₗ
        constConnecting R M y₀ hK k m s (Function.update s c' true)) :=
  LinearMap.ext fun y => eq_neg_of_add_eq_zero_left
    (vertexConnecting_vertexConnecting_add R M hK (s := ⟨s⟩) hs hcc hc hc' (k + m) y)

end CubePlus

end Burnside
