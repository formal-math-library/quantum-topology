/-
The filtration of the realisation of a diagram on the cube by the number of coordinates `1`.
-/
import Canon.Lemmas.Algebra.CubeSigns
import Canon.Lemmas.Burnside.CubeCoordinateSum
import Canon.Lemmas.Burnside.CubePlusOrder
import Canon.Lemmas.Burnside.CubeRestrictSplit
import Canon.Lemmas.Burnside.CubeWeightSets

/-!
# The weight filtration of the realisation of a diagram on the cube

The vertices of the cube of weight less than `m` form a set that no morphism leaves, and the
vertices of weight `m` form its complement in the set of the vertices of weight less than
`m + 1`.  So the parts of the realisation of a diagram over these sets form a filtration whose
quotients are the parts over the vertices of a given weight.

For a diagram with cofibre sequences the cohomology of the parts of the filtration and of its
quotients forms long exact sequences.  The *cellular differential* is the composite of the
homomorphism from the cohomology of the quotient of weight `m` to the cohomology of the part of
weight at most `m` and the connecting homomorphism to the quotient of weight `m + 1`.  Its
component from a vertex `v` of weight `m` to a vertex `w` of weight `m + 1` is the connecting
homomorphism of the cofibre triple `({v}, {v, w}, {w})`.

## Main definitions

* `Burnside.CubePlus.cellularDifferential R M hG m q`: the cellular differential.

## Main results

* `Burnside.CubePlus.restrictCohomologyMap_cellularDifferential`: the components of the cellular
  differential.
-/

universe w v u

open CategoryTheory HomotopyCoherentDiagram Topology AlgebraicTopology

namespace Burnside


namespace CubePlus

open Cube

variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]
  {n : ℕ} {X : Cube n → Type w} [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}
  {G : HomotopyCoherentDiagram X base} (hG : HasCofibreSequences G)

/-- **The cellular differential** of a diagram on the cube with cofibre sequences: the
homomorphism from the cohomology of the part of the realisation over the vertices of weight `m`
to the cohomology in the next degree of the part over the vertices of weight `m + 1`, the
composite of the homomorphism to the cohomology of the part over the vertices of weight at
most `m` and the connecting homomorphism of the next step of the weight filtration. -/
noncomputable def cellularDifferential (m q : ℕ) :
    restrictCohomology R M G (level n m) (isCofibreTriple_below n m).isConvex_right q →ₗ[R]
      restrictCohomology R M G (level n (m + 1)) (isCofibreTriple_below n (m + 1)).isConvex_right
        (q + 1) :=
  (restrictConnecting R M hG (isCofibreTriple_below n (m + 1)) q).comp
    (restrictCohomologyMap R M G (isCofibreTriple_below n m).isConvex
      (isCofibreTriple_below n m).isConvex_right (isCofibreTriple_below n m).isRestrictable_right
      q)

/-- **The components of the cellular differential.**  For a vertex `v` of weight `m` and a
vertex `w` of weight `m + 1`, the cellular differential of a class pulled back from the part
over `v`, restricted to the part over `w`, is the image of the class under the connecting
homomorphism of the cofibre triple `({v}, {v, w}, {w})`. -/
theorem restrictCohomologyMap_cellularDifferential {m : ℕ} {v w : Cube n} (hv : v.weight = m)
    (hw : w.weight = m + 1) (q : ℕ)
    (e : restrictCohomology R M G {v} (isCofibreTriple_pair hv hw).isConvex_left q) :
    restrictCohomologyMap R M G (isCofibreTriple_pair hv hw).isConvex_right
        (isCofibreTriple_below n (m + 1)).isConvex_right
        (isRestrictable_singleton_of_antichain (isAntichain_level n (m + 1)) (mem_level.2 hw))
        (q + 1)
        (cellularDifferential R M hG m q
          (restrictCohomologyMap R M G (isCofibreTriple_below n m).isConvex_right
            (isCofibreTriple_pair hv hw).isConvex_left
            (isRestrictable_of_antichain_singleton (isAntichain_level n m) (mem_level.2 hv)) q e)) =
      restrictConnecting R M hG (isCofibreTriple_pair hv hw) q e := by
  have hmid := isCofibreTriple_below_insert (n := n) hw
  -- the collapse onto the vertex `v`, from the part over the vertices of weight at most `m`
  have h1 : restrictCohomologyMap R M G (isCofibreTriple_below n m).isConvex
      (isCofibreTriple_below n m).isConvex_right (isCofibreTriple_below n m).isRestrictable_right
      q (restrictCohomologyMap R M G (isCofibreTriple_below n m).isConvex_right
        (isCofibreTriple_pair hv hw).isConvex_left
        (isRestrictable_of_antichain_singleton (isAntichain_level n m) (mem_level.2 hv)) q e) =
      restrictCohomologyMap R M G hmid.isConvex_left (isCofibreTriple_pair hv hw).isConvex_left
        (isRestrictable_below_singleton hv) q e :=
    restrictCohomologyMap_restrictCohomologyMap R M G _ _ _ _ _ _
      (fun c hc => by
        obtain ⟨hc1, hc2⟩ := hc
        rw [Set.mem_singleton_iff] at hc2
        rw [hc2]
        exact mem_level.2 hv) q e
  -- the restriction to the vertex `w` of the connecting homomorphism of the filtration
  have h2 := restrictConnecting_restrictCohomologyMap R M hG hmid
    (isCofibreTriple_below n (m + 1)) (isRestrictable_refl _) (isRestrictable_insert_below hw)
    (isRestrictable_singleton_of_antichain (isAntichain_level n (m + 1)) (mem_level.2 hw))
    (fun c hc _ => hc)
    (fun c hc hc' => by
      have hc'' : c.weight = m + 1 := mem_level.1 hc'
      refine ⟨fun _ => mem_below.2 (by omega), fun _ => ?_⟩
      rcases hc with rfl | hc
      · rfl
      · have := mem_below.1 hc
        omega) q
    (restrictCohomologyMap R M G hmid.isConvex_left (isCofibreTriple_pair hv hw).isConvex_left
      (isRestrictable_below_singleton hv) q e)
  rw [restrictCohomologyMap_self] at h2
  -- the connecting homomorphism of the pair of vertices
  have h3 := restrictConnecting_restrictCohomologyMap R M hG hmid (isCofibreTriple_pair hv hw)
    (isRestrictable_below_singleton hv) (isRestrictable_insert_pair hv hw) (isRestrictable_refl _)
    (fun c hc hc' => by
      rcases hc' with rfl | rfl
      · rfl
      · have := mem_below.1 hc
        omega)
    (fun c _ hc' => ⟨fun _ => Or.inr hc', fun _ => hc'⟩) q e
  rw [restrictCohomologyMap_self] at h3
  rw [cellularDifferential, LinearMap.comp_apply, h1, ← h2, h3]

/-- The cellular differential squares to zero. -/
theorem cellularDifferential_cellularDifferential (m q : ℕ)
    (x : restrictCohomology R M G (level n m) (isCofibreTriple_below n m).isConvex_right q) :
    cellularDifferential R M hG (m + 1) (q + 1) (cellularDifferential R M hG m q x) = 0 := by
  unfold cellularDifferential
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    (exact_restrictConnecting_restrictCohomologyMap R M hG
      (isCofibreTriple_below n (m + 1)) q).apply_apply_eq_zero]
  exact map_zero _

open Classical in
/-- The connecting homomorphism from the cohomology of the part of the realisation over a
vertex `v` to the cohomology of the part over a vertex `w`: the connecting homomorphism of the
cofibre triple `({v}, {v, w}, {w})` if these sets form one, and zero otherwise. -/
noncomputable def vertexConnecting (v w : Cube n) (q : ℕ) :
    restrictCohomology R M G {v} (isConvex_singleton v) q →ₗ[R]
      restrictCohomology R M G {w} (isConvex_singleton w) (q + 1) :=
  if h : IsCofibreTriple ({v} : Set (Cube n)) {v, w} {w} then restrictConnecting R M hG h q else 0

/-- The connecting homomorphism between the parts over two vertices that form a cofibre
triple. -/
theorem vertexConnecting_of_isCofibreTriple {v w : Cube n}
    (h : IsCofibreTriple ({v} : Set (Cube n)) {v, w} {w}) (q : ℕ) :
    vertexConnecting R M hG v w q = restrictConnecting R M hG h q :=
  dif_pos h

/-- The connecting homomorphism from the part over `v` to the part over `w` vanishes if there
is no morphism from `w` to `v`. -/
theorem vertexConnecting_eq_zero {v w : Cube n} (hvw : IsEmpty (w ⟶ v)) (q : ℕ) :
    vertexConnecting R M hG v w q = 0 := by
  by_cases h : IsCofibreTriple ({v} : Set (Cube n)) {v, w} {w}
  · rw [vertexConnecting_of_isCofibreTriple R M hG h]
    have hr : IsRestrictable ({v, w} : Set (Cube n)) {v} := fun x y hxy hx hy => by
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rcases hx with rfl | rfl
      · exact ⟨rfl, Or.inl rfl⟩
      · exact (hvw.false hxy.some).elim
    refine LinearMap.ext fun e => ?_
    have he : e = restrictCohomologyMap R M G h.isConvex_left h.isConvex h.isRestrictable_left q
        (restrictCohomologyMap R M G h.isConvex h.isConvex_left hr q e) := by
      rw [restrictCohomologyMap_restrictCohomologyMap R M G h.isConvex_left h.isConvex
        h.isConvex_left h.isRestrictable_left hr (isRestrictable_refl _)
        (fun c hc => Or.inl hc.1) q e, restrictCohomologyMap_self]
    rw [he, (exact_restrictCohomologyMap_restrictConnecting R M hG h q).apply_apply_eq_zero]
    rfl
  · exact dif_neg h

/-- **The cellular differential in terms of the vertices.**  The restriction to the part over a
vertex `w` of weight `m + 1` of the cellular differential of a class is the sum, over the
vertices `v` of weight `m`, of the images under the connecting homomorphisms from `v` to `w` of
the restrictions of the class to the parts over the vertices `v`. -/
theorem restrictCohomologyMap_cellularDifferential_eq_sum {m : ℕ}
    [Fintype {v : Cube n // v.weight = m}] {w : Cube n} (hw : w.weight = m + 1) (q : ℕ)
    (x : restrictCohomology R M G (level n m) (isCofibreTriple_below n m).isConvex_right q) :
    restrictCohomologyMap R M G (isConvex_singleton w)
        (isCofibreTriple_below n (m + 1)).isConvex_right
        (isRestrictable_singleton_of_antichain (isAntichain_level n (m + 1)) (mem_level.2 hw))
        (q + 1) (cellularDifferential R M hG m q x) =
      ∑ v : {v : Cube n // v.weight = m}, vertexConnecting R M hG v.1 w q
        (restrictCohomologyMap R M G (isConvex_singleton v.1)
          (isCofibreTriple_below n m).isConvex_right
          (isRestrictable_singleton_of_antichain (isAntichain_level n m) (mem_level.2 v.2)) q
          x) := by
  have hx : x = (restrictCohomologyVertexEquiv R M hG (isAntichain_level n m) q).symm
      (restrictCohomologyVertexEquiv R M hG (isAntichain_level n m) q x) :=
    (LinearEquiv.symm_apply_apply _ x).symm
  let _ : Fintype ↥(level n m) := ‹Fintype {v : Cube n // v.weight = m}›
  conv_lhs => rw [hx]
  rw [restrictCohomologyVertexEquiv_symm_apply R M hG (isAntichain_level n m) q, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [restrictCohomologyVertexEquiv_apply]
  exact (restrictCohomologyMap_cellularDifferential R M hG v.2 hw q _).trans
    (vertexConnecting_of_isCofibreTriple R M hG (isCofibreTriple_pair v.2 hw) q ▸ rfl)

/-- **The cellular differential in terms of the edges.**  The restriction to the part over a
vertex `w` of weight `m + 1` of the cellular differential of a class is the sum, over the
coordinates `c` of `w` that are `1`, of the images under the connecting homomorphisms of the
restrictions of the class to the parts over the vertices `w` with `c` replaced by `0`. -/
theorem restrictCohomologyMap_cellularDifferential_eq_sum_coord {m : ℕ} {w : Cube n}
    (hw : w.weight = m + 1) (q : ℕ)
    (x : restrictCohomology R M G (level n m) (isCofibreTriple_below n m).isConvex_right q) :
    restrictCohomologyMap R M G (isConvex_singleton w)
        (isCofibreTriple_below n (m + 1)).isConvex_right
        (isRestrictable_singleton_of_antichain (isAntichain_level n (m + 1)) (mem_level.2 hw))
        (q + 1) (cellularDifferential R M hG m q x) =
      ∑ c : Fin n, if h : w.vertex c = true then
        vertexConnecting R M hG ⟨Function.update w.vertex c false⟩ w q
          (restrictCohomologyMap R M G (isConvex_singleton _)
            (isCofibreTriple_below n m).isConvex_right
            (isRestrictable_singleton_of_antichain (isAntichain_level n m)
              (mem_level.2 (CubeCochain.weight_update_false hw h))) q x)
      else 0 := by
  let _ : Fintype {v : Cube n // v.weight = m} := Fintype.ofFinite _
  rw [restrictCohomologyMap_cellularDifferential_eq_sum R M hG hw q x]
  exact sum_weight_eq_sum_coord w hw
    (fun v => vertexConnecting R M hG v.1 w q
      (restrictCohomologyMap R M G (isConvex_singleton v.1)
        (isCofibreTriple_below n m).isConvex_right
        (isRestrictable_singleton_of_antichain (isAntichain_level n m) (mem_level.2 v.2)) q x))
    fun v hv => by rw [vertexConnecting_eq_zero R M hG hv, LinearMap.zero_apply]

/-- **The two ways around a face of the cube cancel.**  For a vertex `s` whose coordinates `c`
and `c'` are `0`, the composites of the connecting homomorphisms from `s` to the vertex with
both coordinates changed to `1`, through the vertex with `c` changed and through the vertex
with `c'` changed, add up to zero. -/
theorem vertexConnecting_vertexConnecting_add {m : ℕ} {s : Cube n} (hs : s.weight = m)
    {c c' : Fin n} (hcc : c ≠ c') (hc : s.vertex c = false) (hc' : s.vertex c' = false) (q : ℕ)
    (y : restrictCohomology R M G {s} (isConvex_singleton s) q) :
    vertexConnecting R M hG ⟨Function.update s.vertex c true⟩
        ⟨Function.update (Function.update s.vertex c true) c' true⟩ (q + 1)
        (vertexConnecting R M hG s ⟨Function.update s.vertex c true⟩ q y) +
      vertexConnecting R M hG ⟨Function.update s.vertex c' true⟩
        ⟨Function.update (Function.update s.vertex c true) c' true⟩ (q + 1)
        (vertexConnecting R M hG s ⟨Function.update s.vertex c' true⟩ q y) = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : Cube n,
      u = ⟨Function.update (Function.update s.vertex c true) c' true⟩ := ⟨_, rfl⟩
  rw [← hu]
  have huv : u.vertex = Function.update (Function.update s.vertex c true) c' true := by rw [hu]
  have hu2 : u.weight = m + 1 + 1 := by
    change CubeSigns.weight u.vertex = m + 1 + 1
    rw [huv, CubeSigns.weight_update_true
      (by rw [Function.update_of_ne hcc.symm]; exact hc'), CubeSigns.weight_update_true hc]
    exact congrArg (· + 1 + 1) hs
  have huc' : u.vertex c' = true := by rw [huv, Function.update_self]
  have huc : u.vertex c = true := by
    rw [huv, Function.update_of_ne hcc, Function.update_self]
  -- the two vertices between `s` and `u`
  have ht1 : (⟨Function.update u.vertex c' false⟩ : Cube n) =
      ⟨Function.update s.vertex c true⟩ := by
    refine congrArg Cube.mk ?_
    rw [huv, Function.update_idem, Function.update_eq_self_iff, Function.update_of_ne hcc.symm,
      hc']
  have ht2 : (⟨Function.update u.vertex c false⟩ : Cube n) =
      ⟨Function.update s.vertex c' true⟩ := by
    refine congrArg Cube.mk ?_
    rw [huv, Function.update_comm hcc.symm, Function.update_idem,
      (Function.update_eq_self_iff (f := s.vertex) (a := c) (b := false)).2 hc.symm]
  -- the class pulled back from `s`, and the vanishing of the square of the differential
  obtain ⟨x, hx⟩ : ∃ x, x = restrictCohomologyMap R M G
      (isCofibreTriple_below n m).isConvex_right (isConvex_singleton s)
      (isRestrictable_of_antichain_singleton (isAntichain_level n m) (mem_level.2 hs)) q y :=
    ⟨_, rfl⟩
  have h0 := congrArg (restrictCohomologyMap R M G (isConvex_singleton u)
    (isCofibreTriple_below n (m + 1 + 1)).isConvex_right
    (isRestrictable_singleton_of_antichain (isAntichain_level n (m + 1 + 1)) (mem_level.2 hu2))
    (q + 1 + 1)) (cellularDifferential_cellularDifferential R M hG m q x)
  rw [_root_.map_zero, restrictCohomologyMap_cellularDifferential_eq_sum_coord R M hG hu2 (q + 1)]
    at h0
  have hterm : ∀ (c'' : Fin n) (h : u.vertex c'' = true),
      restrictCohomologyMap R M G (isConvex_singleton _)
        (isCofibreTriple_below n (m + 1)).isConvex_right
        (isRestrictable_singleton_of_antichain (isAntichain_level n (m + 1))
          (mem_level.2 (CubeCochain.weight_update_false hu2 h))) (q + 1)
        (cellularDifferential R M hG m q x) =
      vertexConnecting R M hG s ⟨Function.update u.vertex c'' false⟩ q y := by
    intro c'' h
    rw [hx]
    exact (restrictCohomologyMap_cellularDifferential R M hG hs
      (CubeCochain.weight_update_false hu2 h) q y).trans
      (vertexConnecting_of_isCofibreTriple R M hG
        (isCofibreTriple_pair hs (CubeCochain.weight_update_false hu2 h)) q ▸ rfl)
  have hcongr : ∀ t t' : Cube n, t = t' →
      vertexConnecting R M hG t u (q + 1) (vertexConnecting R M hG s t q y) =
        vertexConnecting R M hG t' u (q + 1) (vertexConnecting R M hG s t' q y) := by
    rintro t _ rfl
    rfl
  rw [Fintype.sum_eq_add c' c hcc.symm] at h0
  · rw [dif_pos huc', dif_pos huc, hterm c' huc', hterm c huc, hcongr _ _ ht1,
      hcongr _ _ ht2] at h0
    exact h0
  · rintro c'' ⟨h1, h2⟩
    by_cases h : u.vertex c'' = true
    · rw [dif_pos h, hterm c'' h]
      have hs'' : s.vertex c'' = true := by
        rw [huv, Function.update_of_ne h1, Function.update_of_ne h2] at h
        exact h
      rw [vertexConnecting_eq_zero R M hG (v := s) (w := ⟨Function.update u.vertex c'' false⟩)
        ⟨fun f => by
          have hle : s.vertex c'' ≤ Function.update u.vertex c'' false c'' := f.down.down c''
          rw [Function.update_self, hs''] at hle
          exact absurd hle (by decide)⟩ q, LinearMap.zero_apply, _root_.map_zero]
    · rw [dif_neg h]

end CubePlus

end Burnside
