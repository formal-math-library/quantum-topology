/-
The cohomology of the parts over one vertex of the realisation of an identity diagram.
-/
import Canon.Lemmas.Burnside.CubeConstantCohomology
import Canon.Lemmas.Burnside.CubeRestrictBottom

/-!
# The parts over one vertex of the realisation of an identity diagram

Let `Y` be a compact Hausdorff space with a cofibred base point whose cohomology relative to the
base point is concentrated in degree `k`, and consider the identity diagram of `Y` on the cube
category `2^n`.  The part of its realisation over a vertex `v` with `m` coordinates `1` is an
`m`-fold suspension of `Y`, so its cohomology relative to the base point is concentrated in
degree `k + m`.  This file proves the vanishing in the other degrees, by induction on `m`: the
part over the vertex `(0, …, 0)` is `Y`, and for a vertex `v` and the vertex `s` below it along
an edge, the part over the pair `{s, v}` has no cohomology, so the connecting homomorphism of
the cofibre triple `({s}, {s, v}, {v})` maps the cohomology of the part over `s` onto the
cohomology of the part over `v`, one degree higher.

## Main results

* `Burnside.CubePlus.subsingleton_restrictCohomology_constDiagram_singleton_of_pair`: the
  vanishing, from the vanishing of the cohomology of the parts over the edges.
* `Burnside.CubePlus.subsingleton_restrictCohomology_constDiagram_singleton`: the vanishing.
-/

universe w v u

open CategoryTheory HomotopyCoherentDiagram Topology AlgebraicTopology

namespace Burnside

namespace Cube

variable {n : ℕ}

/-- A vertex of the cube without a coordinate `1` is the vertex `(0, …, 0)`. -/
theorem eq_zero_of_weight_eq_zero {v : Cube n} (h : v.weight = 0) : v = ⟨fun _ => false⟩ := by
  obtain ⟨f⟩ := v
  refine congrArg Cube.mk (funext fun i => ?_)
  by_contra hi
  have hmem : i ∈ Finset.univ.filter fun i => f i = true :=
    Finset.mem_filter.2 ⟨Finset.mem_univ i, by simpa using hi⟩
  rw [Cube.weight, Finset.card_eq_zero] at h
  rw [h] at hmem
  exact absurd hmem (Finset.notMem_empty i)

/-- A vertex of the cube of positive weight has a coordinate `1`. -/
theorem exists_vertex_eq_true_of_weight {v : Cube n} {m : ℕ} (h : v.weight = m + 1) :
    ∃ c, v.vertex c = true := by
  have hpos : 0 < (Finset.univ.filter fun i => v.vertex i = true).card := by
    rw [← Cube.weight, h]
    exact Nat.succ_pos m
  obtain ⟨c, hc⟩ := Finset.card_pos.1 hpos
  exact ⟨c, (Finset.mem_filter.1 hc).2⟩

end Cube

namespace CubePlus

variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] {n : ℕ}
  {Y : Type w} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {y₀ : Y}

/-- **The cohomology of the parts over one vertex of the realisation of an identity diagram is
concentrated in one degree**, if the parts over the edges have no cohomology.  Let `Y` be a
compact Hausdorff space with a cofibred base point `y₀` whose cohomology relative to `y₀`
vanishes outside the degree `k`, and suppose that the cohomology of the part of the realisation
of the identity diagram of `Y` over every pair of vertices joined by an edge vanishes.  Then
the cohomology of the part over a vertex `v` vanishes outside the degree `k` plus the number of
coordinates `1` of `v`. -/
theorem subsingleton_restrictCohomology_constDiagram_singleton_of_pair
    (hb : Cofibred ({y₀} : Set Y)) (k : ℕ)
    (hY : ∀ i, i ≠ k → Subsingleton (relativeCohomology R Y M {y₀} i))
    (hpair : ∀ {s t : Cube n} (c : Fin n), s.vertex c = false →
      t.vertex = Function.update s.vertex c true → ∀ (hS : IsConvex ({s, t} : Set (Cube n)))
      (q : ℕ), Subsingleton (restrictCohomology R M (Cube.constDiagram n Y y₀) {s, t} hS q))
    (v : Cube n) (i : ℕ) (hi : i ≠ k + v.weight) :
    Subsingleton (restrictCohomology R M (Cube.constDiagram n Y y₀) {v}
      (Cube.isConvex_singleton v) i) := by
  suffices H : ∀ (m : ℕ) (v : Cube n), v.weight = m → ∀ i, i ≠ k + m →
      Subsingleton (restrictCohomology R M (Cube.constDiagram n Y y₀) {v}
        (Cube.isConvex_singleton v) i) from H v.weight v rfl i hi
  intro m
  induction m with
  | zero =>
    intro v hv i hi
    obtain rfl := Cube.eq_zero_of_weight_eq_zero hv
    obtain ⟨e, he, -⟩ := exists_homeomorph_restrictHocolim_zero (Cube.constDiagram n Y y₀)
      (Cube.isConvex_singleton _)
    have := hY i (by simpa using hi)
    exact (relativeCohomology.bijective_pointedMap_of_homeomorph R M i e he).1.subsingleton
  | succ m ih =>
    intro v hv i hi
    obtain ⟨c, hc⟩ := Cube.exists_vertex_eq_true_of_weight hv
    have hs : (Cube.mk (Function.update v.vertex c false)).weight = m :=
      CubeCochain.weight_update_false hv hc
    have hK : HasCofibreSequences (Cube.constDiagram n Y y₀) :=
      hasCofibreSequences (Cube.constDiagram n Y y₀) fun _ => hb
    have h := Cube.isCofibreTriple_pair hs hv
    have hmid : ∀ q, Subsingleton (restrictCohomology R M (Cube.constDiagram n Y y₀)
        {Cube.mk (Function.update v.vertex c false), v} h.isConvex q) := fun q =>
      hpair c (Function.update_self c false v.vertex)
        (by rw [Function.update_idem, Function.update_eq_self_iff.2 hc.symm]) h.isConvex q
    cases i with
    | zero =>
      exact (injective_restrictCohomologyMap_zero R M hK h).subsingleton
    | succ j =>
      have := ih _ hs j (by omega)
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, rfl⟩ := (exact_restrictConnecting_restrictCohomologyMap R M hK h j x).1
        (Subsingleton.elim _ _)
      obtain ⟨b, rfl⟩ := (exact_restrictConnecting_restrictCohomologyMap R M hK h j y).1
        (Subsingleton.elim _ _)
      rw [Subsingleton.elim a b]

/-- **The cohomology of the parts over one vertex of the realisation of an identity diagram is
concentrated in one degree.**  Let `Y` be a compact Hausdorff space with a cofibred base point
`y₀` whose cohomology relative to `y₀` vanishes outside the degree `k`.  Then the cohomology of
the part over a vertex `v` of the realisation of the identity diagram of `Y` on the cube
vanishes outside the degree `k` plus the number of coordinates `1` of `v`. -/
theorem subsingleton_restrictCohomology_constDiagram_singleton (hb : Cofibred ({y₀} : Set Y))
    (k : ℕ) (hY : ∀ i, i ≠ k → Subsingleton (relativeCohomology R Y M {y₀} i)) (v : Cube n)
    (i : ℕ) (hi : i ≠ k + v.weight) :
    Subsingleton (restrictCohomology R M (Cube.constDiagram n Y y₀) {v}
      (Cube.isConvex_singleton v) i) :=
  subsingleton_restrictCohomology_constDiagram_singleton_of_pair R M hb k hY
    (fun c hs ht hS q => subsingleton_restrictCohomology_constDiagram_pair R M y₀ c hs ht hS q)
    v i hi

end CubePlus

end Burnside
