/-
Tests for the set of combinatorial Euler structures.
-/
import Canon.AlgebraicTopology.CombinatorialEulerStructure
import Canon.Lemmas.EulerStructure.CircleArc
import Canon.Lemmas.EulerStructure.Components
import Canon.Lemmas.EulerStructure.Prod
import Canon.Lemmas.EulerStructure.Spider
import Canon.Lemmas.EulerStructure.Sum

/-!
# Tests for the set `Eul(X)` of combinatorial Euler structures

For a finite CW complex `X` (a Mathlib CW structure on `Set.univ`):

* the relation `ξ / η = 1` between Euler chains is an equivalence relation, two Euler chains
  have the same class exactly when it holds, every combinatorial Euler structure is a class, and
  the classes are the Euler structures `Topology.CWComplex.EulerStructure X`;
* the class can be read off any computation of the quotient: if `h` is the quotient `ξ / η`,
  for some choice of the paths, then `[ξ] = [η]` exactly when `h` is trivial; adding a cycle to
  an Euler chain keeps its class exactly when the cycle is null-homologous, and, once an Euler
  chain `ξ` is fixed, every class is `[ξ + z]` for a cycle `z` whose homology class is unique;
* `Eul(X)` is non-void exactly when the alternating number of the cells in every connected
  component vanishes (for a Hausdorff `X`), that is, when the alternating number of all cells
  vanishes if `X` is path connected; a non-empty finite discrete space has no combinatorial
  Euler structure;
* on a path-connected `X`, every combinatorial Euler structure is the class of a spider with any
  prescribed centre `x`: an alternating sum of singular 1-simplices running from `x` to a point
  of each cell;
* for a disjoint union, `Eul(X ⊔ Y) = Eul(X) × Eul(Y)`: the classes of two Euler chains go to
  the class of the sum of their images; so `X ⊔ Y` has no combinatorial Euler structure as soon
  as the alternating number of the cells of `X` does not vanish, whatever `Y` is;
* the torus `S¹ × S¹`, the product of two circles with one vertex and one edge, and the
  three-dimensional torus have combinatorial Euler structures;
* on the circle with one vertex and one edge, the projection of the segment of the line from a
  point `s` of the open interval `(0, 1)` to an integer `m` is the chain of an Euler chain, whose
  point in the edge is `s`; the Euler chains of the segments from `s` to `m` and from `t` to `n`
  have the same class exactly when `m = n`, whatever the points `s` and `t` are, and every
  combinatorial Euler structure of the circle is the class of the segment from `1 / 2` to exactly
  one integer: the set `Eul(S¹)` is a copy of `ℤ`; adding a loop that winds `k` times to an Euler
  chain keeps its class only for `k = 0`.
-/

universe u

namespace Topology

namespace CombinatorialEulerStructureSanity

open CategoryTheory AlgebraicTopology CWComplex RelCWComplex

section Classes

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
  [fin : CWComplex.Finite (Set.univ : Set X)]

/-- The relation `ξ / η = 1` between the Euler chains of a finite CW complex is an equivalence
relation. -/
theorem equivalence_isQuotient_zero :
    Equivalence fun ξ η : EulerChain X => ξ.IsQuotient η 0 :=
  ⟨fun ξ => ξ.isQuotient_self, fun h => by simpa using h.symm,
    fun h h' => by simpa using h.trans h'⟩

/-- Two Euler chains have the same class in `Eul(X)` exactly when their quotient is trivial. -/
theorem mk_eq_mk_iff (ξ η : EulerChain X) :
    CombinatorialEulerStructure.mk ξ = CombinatorialEulerStructure.mk η ↔ ξ.IsQuotient η 0 :=
  EulerStructure.mk_eq_mk_iff ξ η

/-- Every combinatorial Euler structure is the class of an Euler chain. -/
theorem exists_mk_eq (e : CombinatorialEulerStructure X) :
    ∃ ξ, CombinatorialEulerStructure.mk ξ = e :=
  EulerStructure.exists_mk_eq e

/-- The combinatorial Euler structures are the Euler structures
`Topology.CWComplex.EulerStructure X`, the class of an Euler chain being its Euler structure. -/
theorem exists_equiv_eulerStructure :
    ∃ e : CombinatorialEulerStructure X ≃ EulerStructure X,
      ∀ ξ, e (CombinatorialEulerStructure.mk ξ) = EulerStructure.mk ξ :=
  ⟨Equiv.refl _, fun _ => rfl⟩

/-- The class can be read off any computation of the quotient: if `h` is the quotient of `ξ` by
`η`, for some choice of the paths inside the cells, then `ξ` and `η` have the same class exactly
when `h` is trivial. -/
theorem mk_eq_mk_iff_of_isQuotient {ξ η : EulerChain X}
    {h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (hq : ξ.IsQuotient η h) :
    CombinatorialEulerStructure.mk ξ = CombinatorialEulerStructure.mk η ↔ h = 0 := by
  rw [mk_eq_mk_iff]
  exact ⟨fun h0 => hq.unique h0, fun h0 => h0 ▸ hq⟩

/-- Adding a cycle to an Euler chain keeps its class exactly when the cycle is
null-homologous. -/
theorem mk_addCycle_eq_mk_iff (ξ : EulerChain X)
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1) :
    CombinatorialEulerStructure.mk (ξ.addCycle z) = CombinatorialEulerStructure.mk ξ ↔
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = 0 :=
  mk_eq_mk_iff_of_isQuotient (ξ.isQuotient_addCycle z rfl)

/-- Once an Euler chain `ξ` is fixed, every combinatorial Euler structure is the class of
`ξ + z` for a cycle `z`, and the homology class of `z` is unique: the set `Eul(X)` is a copy of
`H₁(X)`. -/
theorem existsUnique_homologyπ_mk_addCycle (ξ : EulerChain X)
    (e : CombinatorialEulerStructure X) :
    ∃! h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X),
      ∃ z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1,
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = h ∧
        CombinatorialEulerStructure.mk (ξ.addCycle z) = e := by
  obtain ⟨η, rfl⟩ := exists_mk_eq e
  obtain ⟨h, hq⟩ := η.exists_isQuotient ξ
  refine ⟨h, ⟨EulerStructure.cycleOfClass h, EulerStructure.homologyπ_cycleOfClass h, ?_⟩, ?_⟩
  · refine (mk_eq_mk_iff_of_isQuotient
      ((ξ.isQuotient_addCycle _ (EulerStructure.homologyπ_cycleOfClass h)).trans hq.symm)).2 ?_
    rw [add_neg_cancel]
  · rintro h' ⟨z, hz, he⟩
    have h1 := ((mk_eq_mk_iff _ _).1 he).symm.trans (ξ.isQuotient_addCycle z hz)
    rw [neg_zero, zero_add] at h1
    exact h1.unique hq

end Classes

section Existence

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
  [fin : CWComplex.Finite (Set.univ : Set X)]

/-- A path-connected finite CW complex has a combinatorial Euler structure exactly when the
alternating number of its cells, its Euler characteristic, vanishes. -/
theorem nonempty_iff [PathConnectedSpace X] :
    Nonempty (CombinatorialEulerStructure X) ↔
      signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) = 0 :=
  nonempty_eulerStructure_iff

/-- A finite CW complex in a Hausdorff space has a combinatorial Euler structure exactly when,
for every point `x`, the alternating number of the cells with centre in the connected component
of `x` vanishes: the Euler characteristic of every connected component is zero. -/
theorem nonempty_iff_forall_connectedComponent [T2Space X]
    [∀ x : X, DecidablePred fun c : Σ n, cell (Set.univ : Set X) n =>
      map (C := (Set.univ : Set X)) c.1 c.2 0 ∈ connectedComponent x] :
    Nonempty (CombinatorialEulerStructure X) ↔ ∀ x : X,
      signedCellSum (fun c : Σ n, cell (Set.univ : Set X) n =>
        if map (C := (Set.univ : Set X)) c.1 c.2 0 ∈ connectedComponent x then (1 : ℤ)
          else 0) = 0 :=
  nonempty_eulerStructure_iff_forall_connectedComponent

/-- A non-empty discrete space with finitely many points, with its CW structure of points, has
no combinatorial Euler structure: its Euler characteristic is positive. -/
theorem isEmpty_of_discreteTopology {Y : Type u} [TopologicalSpace Y] [DiscreteTopology Y]
    [Nonempty Y] [fin : CWComplex.Finite (Set.univ : Set Y)] :
    IsEmpty (CombinatorialEulerStructure Y) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨ξ, -⟩ := exists_mk_eq e
  have h := ξ.signedCellSum_one
  have : _root_.Finite (Σ n, cell (Set.univ : Set Y) n) := RelCWComplex.finite_cells_of_finite
  let _ : Fintype (Σ n, cell (Set.univ : Set Y) n) := Fintype.ofFinite _
  have h1 : ∀ c : Σ n, cell (Set.univ : Set Y) n, (-1 : ℤ) ^ c.1 • (1 : ℤ) = 1 := by
    rintro ⟨_ | n, i⟩
    · simp
    · exact i.elim
  rw [signedCellSum_eq_finsum, finsum_eq_sum_of_fintype] at h
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have hne : Nonempty (Σ n, cell (Set.univ : Set Y) n) :=
    ⟨⟨0, ⟨Classical.arbitrary Y, Set.mem_univ _⟩⟩⟩
  have hpos : 0 < Fintype.card (Σ n, cell (Set.univ : Set Y) n) := Fintype.card_pos
  omega

/-- **Spiders.** Every combinatorial Euler structure of a path-connected finite CW complex is
the class of a spider with any prescribed centre `x`: an Euler chain whose chain is the
alternating sum `∑ c, (-1) ^ dim c • σ c` of singular 1-simplices `σ c` running from `x` to its
point in the cell `c`. -/
theorem exists_spider [PathConnectedSpace X] (e : CombinatorialEulerStructure X) (x : X) :
    ∃ (ξ : EulerChain X) (σ : (Σ n, cell (Set.univ : Set X) n) → C(stdSimplex ℝ (Fin 2), X)),
      (∀ c, σ c (stdSimplex.vertex 0) = x) ∧ (∀ c, σ c (stdSimplex.vertex 1) = ξ.point c) ∧
      ξ.chain = signedCellSum (fun c => simplexChain (σ c)) ∧
      CombinatorialEulerStructure.mk ξ = e :=
  EulerStructure.exists_spider e x

end Existence

section DisjointUnion

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [cwX : CWComplex (Set.univ : Set X)] [cwY : CWComplex (Set.univ : Set Y)]
  [finX : CWComplex.Finite (Set.univ : Set X)] [finY : CWComplex.Finite (Set.univ : Set Y)]

attribute [local instance] CWComplex.sum CWComplex.finite_sum

/-- **Disjoint unions**: `Eul(X ⊔ Y) = Eul(X) × Eul(Y)`.  There is a bijection from the pairs of
a combinatorial Euler structure of `X` and one of `Y` onto the combinatorial Euler structures of
the disjoint union `X ⊕ Y`, which sends the classes of Euler chains `ξ` and `η` to the class of
an Euler chain whose chain is the sum of the images of the chains of `ξ` and of `η`. -/
theorem exists_equiv_sum :
    ∃ e : CombinatorialEulerStructure X × CombinatorialEulerStructure Y ≃
        CombinatorialEulerStructure (X ⊕ Y),
      ∀ (ξ : EulerChain X) (η : EulerChain Y), ∃ ζ : EulerChain (X ⊕ Y),
        ζ.chain =
          ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).map
              (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))).f 1).hom ξ.chain +
          ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).map
              (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))).f 1).hom η.chain ∧
        e (CombinatorialEulerStructure.mk ξ, CombinatorialEulerStructure.mk η) =
          CombinatorialEulerStructure.mk ζ :=
  ⟨Equiv.ofBijective _ EulerStructure.sum_bijective, fun ξ η => ⟨ξ.sum η, ξ.sum_chain η, rfl⟩⟩

/-- **The criterion is per component.** If the alternating number of the cells of `X` does not
vanish, then the disjoint union `X ⊕ Y` has no combinatorial Euler structure, whatever `Y` is:
also when the alternating number of all cells of `X ⊕ Y`, the sum of those of `X` and of `Y`,
vanishes. -/
theorem isEmpty_sum_left
    (hX : signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) ≠ 0) :
    IsEmpty (CombinatorialEulerStructure (X ⊕ Y)) ∧
      signedCellSum (fun _ : Σ n, cell (Set.univ : Set (X ⊕ Y)) n => (1 : ℤ)) =
        signedCellSum (fun _ : Σ n, cell (Set.univ : Set X) n => (1 : ℤ)) +
          signedCellSum (fun _ : Σ n, cell (Set.univ : Set Y) n => (1 : ℤ)) :=
  ⟨isEmpty_eulerStructure_sum_left hX, signedCellSum_one_sum⟩

end DisjointUnion

section Torus

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex
  CWComplex.prod CWComplex.finite_prod

/-- The torus `S¹ × S¹`, the product of two circles with one vertex and one edge, has a
combinatorial Euler structure. -/
theorem nonempty_torus : Nonempty (CombinatorialEulerStructure (UnitAddCircle × UnitAddCircle)) :=
  nonempty_eulerStructure_torus

/-- The three-dimensional torus `(S¹ × S¹) × S¹`, a closed 3-manifold, has a combinatorial
Euler structure. -/
theorem nonempty_torus_three :
    Nonempty (CombinatorialEulerStructure ((UnitAddCircle × UnitAddCircle) × UnitAddCircle)) :=
  nonempty_eulerStructure_torus_three

end Torus

section Circle

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex

/-- The circle with one vertex and one edge has a combinatorial Euler structure: the class of
the arc from the point `1 / 2` of the edge to the vertex. -/
theorem nonempty_circle : Nonempty (CombinatorialEulerStructure UnitAddCircle) :=
  ⟨CombinatorialEulerStructure.mk (arcEulerChain 2⁻¹ ⟨by norm_num, by norm_num⟩ 0)⟩

/-- **Arcs on the circle.** For points `s`, `t` of the open interval `(0, 1)` and integers `m`,
`n`, the projections to the circle of the segments of the line from `s` to `m` and from `t` to
`n` are the chains of Euler chains `ξ` and `η`, whose points in the edge are `s` and `t`, and
`ξ` and `η` have the same class exactly when `m = n`: the point chosen in the edge does not
matter, the number of turns does. -/
theorem exists_mk_eq_mk_iff_segment {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (m n : ℤ) :
    ∃ ξ η : EulerChain UnitAddCircle,
      ξ.chain = simplexChain (coeMap.comp (segment s m)) ∧
      η.chain = simplexChain (coeMap.comp (segment t n)) ∧
      ξ.point ⟨1, edge⟩ = (s : UnitAddCircle) ∧ η.point ⟨1, edge⟩ = (t : UnitAddCircle) ∧
      (CombinatorialEulerStructure.mk ξ = CombinatorialEulerStructure.mk η ↔ m = n) := by
  refine ⟨arcEulerChain s hs m, arcEulerChain t ht n, rfl, rfl, rfl, rfl, ?_⟩
  rw [mk_eq_mk_iff_of_isQuotient (isQuotient_arcEulerChain hs ht m n),
    LinearEquiv.map_eq_zero_iff, sub_eq_zero]

/-- **The combinatorial Euler structures of the circle.** Every combinatorial Euler structure
of the circle with one vertex and one edge is the class of an Euler chain whose chain is the
projection of the segment of the line from `1 / 2` to an integer `m`, for exactly one `m`: the
set `Eul(S¹)` is a copy of `ℤ`. -/
theorem existsUnique_mk_segment_eq (e : CombinatorialEulerStructure UnitAddCircle) :
    ∃! m : ℤ, ∃ ξ : EulerChain UnitAddCircle,
      ξ.chain = simplexChain (coeMap.comp (segment 2⁻¹ m)) ∧
      CombinatorialEulerStructure.mk ξ = e := by
  have hh : (2⁻¹ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨η, rfl⟩ := exists_mk_eq e
  obtain ⟨h, hq⟩ := η.exists_isQuotient (arcEulerChain 2⁻¹ hh 0)
  refine ⟨homologyOneEquiv h, ⟨arcEulerChain 2⁻¹ hh (homologyOneEquiv h), rfl, ?_⟩, ?_⟩
  · refine (mk_eq_mk_iff_of_isQuotient
      ((isQuotient_arcEulerChain hh hh (homologyOneEquiv h) 0).trans hq.symm)).2 ?_
    rw [sub_zero, LinearEquiv.symm_apply_apply, add_neg_cancel]
  · rintro m ⟨ξ, hξ, hm⟩
    obtain rfl : ξ = arcEulerChain 2⁻¹ hh m := EulerChain.eq_of_chain_eq hξ
    have h1 := ((mk_eq_mk_iff _ _).1 hm).symm.trans (isQuotient_arcEulerChain hh hh m 0)
    rw [neg_zero, zero_add, sub_zero] at h1
    rw [← h1.unique hq, LinearEquiv.apply_symm_apply]

/-- **Adding a loop on the circle.** Adding to an Euler chain `ξ` of the circle the projection
of a path of the line from a point `a` to `a + k`, a loop that winds `k` times around the
circle, keeps the class of `ξ` only for `k = 0`. -/
theorem mk_addCycle_eq_mk_iff_circle (ξ : EulerChain UnitAddCircle)
    (σ : C(stdSimplex ℝ (Fin 2), ℝ)) (k : ℤ)
    (h : σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0) + k)
    (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).cycles 1)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).iCycles 1).hom z =
        simplexChain (coeMap.comp σ)) :
    CombinatorialEulerStructure.mk (ξ.addCycle z) = CombinatorialEulerStructure.mk ξ ↔ k = 0 := by
  rw [mk_addCycle_eq_mk_iff, ← homologyOneEquiv_homologyπ σ k h z hz]
  exact (LinearEquiv.map_eq_zero_iff homologyOneEquiv).symm

end Circle

end CombinatorialEulerStructureSanity

end Topology
