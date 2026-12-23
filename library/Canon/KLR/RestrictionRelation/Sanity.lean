import Canon.KLR.RestrictionRelation
import Canon.KLR.GrothendieckRing.Sanity
import Canon.Lemmas.KLR.RestrictionShiftedOuter

/-!
# Tests for the relation `[Res]` on `K₀(R)`

* `KLRAlgebra.K0.IsRes`: the relation is additive and linear over `ℤ[q, q⁻¹]`, and relates `0`
  to `0`; where the comultiplication `[Res]` of `KLRAlgebra.K0.IsComul` exists, the relation is
  its graph, and a decomposition of the restriction of a module into shifted outer tensor
  products `(M j ⊠ N j){s j}` gives the component `∑ⱼ q^{s j} [M j] ⊗ [N j]` of every element
  related to its class; for the algebras of a graph over a field, the case of the source, the
  relation is a map: every element is related to exactly one; there `1` is related to `1 ⊗ 1`,
  the class `[P_i]` of a vertex to `[P_i] ⊗ 1 + 1 ⊗ [P_i]` and, for an edge, `[P_i] [P_j]` to
  `[P_i] [P_j] ⊗ 1 + [P_i] ⊗ [P_j] + q [P_j] ⊗ [P_i] + 1 ⊗ [P_i] [P_j]`; `1` is not related to
  `0`, and `q · 1` is not related to `1 ⊗ 1`.
-/

namespace KLRAlgebra.RestrictionRelationSanity

universe u v

open CategoryTheory CategoryTheory.Limits LaurentPolynomial
open scoped TensorProduct DirectSum

open GradedModuleCatB KTheory KTheory.GradedK0 KLRAlgebra.GrothendieckRingSanity

section Summand

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] {ν ν' : Multiset I}
  {P : GradedModuleCatB (grading c Q (ν + ν'))}

/-- A restriction decomposition of `P` by families `M` and `N` puts `P` in the relation
`[Res]_{ν,ν'}` with `∑ⱼ [M j] ⊗ [N j]`: the case without shifts. -/
theorem isResOf_of_isRestrictionDecomposition {m : ℕ}
    {M : Fin m → GradedModuleCatB (grading c Q ν)}
    {N : Fin m → GradedModuleCatB (grading c Q ν')}
    (hM : ∀ j, isFGProjective (grading c Q ν) (M j))
    (hN : ∀ j, isFGProjective (grading c Q ν') (N j))
    (h : IsRestrictionDecomposition c Q P M N) :
    K0.IsResOf c Q ν ν' P (∑ j, (of (M j) (hM j) : K₀ c Q ν) ⊗ₜ[ℤ[T;T⁻¹]]
      (of (N j) (hN j) : K₀ c Q ν')) := by
  refine ⟨m, fun j => (M j).shift (-(0 : ℤ)), N, fun _ => 0, hM, hN,
    h.nonempty_iso_biproduct_shift fun _ => 0, Finset.sum_congr rfl fun j _ => ?_⟩
  exact (T_smul_of_shift_neg_tmul_of 0 (hM j) (hN j)).symm

/-- The relation `[Res]_{ν,ν'}` is the graph of a map induced by restriction, where there is
one. -/
theorem isResOf_iff_of_isRestriction
    {res : K₀ c Q (ν + ν') →ₗ[ℤ[T;T⁻¹]] K₀ c Q ν ⊗[ℤ[T;T⁻¹]] K₀ c Q ν'}
    (hres : IsRestriction c Q ν ν' res) (hP : isFGProjective (grading c Q (ν + ν')) P)
    (x : K₀ c Q ν ⊗[ℤ[T;T⁻¹]] K₀ c Q ν') :
    K0.IsResOf c Q ν ν' P x ↔ x = res (of P hP) := by
  constructor
  · rintro ⟨m, M, N, s, hM, hN, ⟨e⟩, rfl⟩
    rw [hres.2 P hP m (fun j => (M j).shift (s j)) N hM hN
      (isRestrictionDecomposition_of_iso_biproduct_shift e)]
    exact Finset.sum_congr rfl fun j _ => T_smul_of_tmul_of (s j) (hM j) (hN j)
  · rintro rfl
    obtain ⟨m, M, N, hM, hN, hdec⟩ := hres.1 P hP
    rw [hres.2 P hP m M N hM hN hdec]
    exact isResOf_of_isRestrictionDecomposition c Q hM hN hdec

end Summand

section Total

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]

/-- A module is totally `[Res]`-related to the value of `[Res]` at its class, and to nothing
else, where `[Res]` is a map. -/
theorem isTotalRes_iff_of_isComul {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsComul c Q Δ) {μ : Multiset I}
    {P : GradedModuleCatB (grading c Q μ)} (hP : isFGProjective (grading c Q μ) P)
    (w : (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)) :
    K0.IsTotalRes c Q μ P w ↔
      w = Δ (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ (of P hP)) := by
  obtain ⟨res, hres, hΔ⟩ := h
  rw [hΔ]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine Finset.sum_congr rfl fun p hp => congrArg _ ?_
    have hp' : p.1 + p.2 = μ := Multiset.mem_antidiagonal.1 (Multiset.mem_toFinset.1 hp)
    have hx' := hx p hp'
    subst hp'
    rw [DirectSum.component.lof_self]
    exact (isResOf_iff_of_isRestriction c Q (hres p.1 p.2) hP _).1 hx'
  · rintro rfl
    refine ⟨fun p => res p.1 p.2 (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q)
      (p.1 + p.2) (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ (of P hP))),
      fun p hp => ?_, rfl⟩
    subst hp
    beta_reduce
    rw [DirectSum.component.lof_self]
    exact (isResOf_iff_of_isRestriction c Q (hres p.1 p.2) hP _).2 rfl

/-- Every element of `K₀(R)` is a combination of classes of finitely generated graded
projective modules, each in its summand. -/
theorem exists_eq_sum_smul_lof_of (y : ⨁ ν, K₀ c Q ν) :
    ∃ (n : ℕ) (μ : Fin n → Multiset I) (P : ∀ t, GradedModuleCatB (grading c Q (μ t)))
      (hP : ∀ t, isFGProjective (grading c Q (μ t)) (P t)) (a : Fin n → ℤ[T;T⁻¹]),
      y = ∑ t, a t • DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (μ t) (of (P t) (hP t)) := by
  have key : ∀ y : ⨁ ν, K₀ c Q ν, y ∈ Submodule.span ℤ[T;T⁻¹]
      {y | ∃ (μ : Multiset I) (P : GradedModuleCatB (grading c Q μ))
        (hP : isFGProjective (grading c Q μ) P),
        y = DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ (of P hP)} := fun y => by
    induction y using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | of ν x =>
      obtain ⟨X, Y, rfl⟩ := SplitK0.exists_of_sub_of x
      rw [map_sub]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨ν, X.obj, X.property, rfl⟩)
        (Submodule.subset_span ⟨ν, Y.obj, Y.property, rfl⟩)
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  obtain ⟨n, a, g, hg⟩ := Submodule.mem_span_set'.1 (key y)
  choose μ P hP hμ using fun t => (g t).2
  exact ⟨n, μ, P, hP, a, hg.symm.trans (Finset.sum_congr rfl fun t _ => by rw [hμ t])⟩

end Total

section Linear

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]

/-- The relation `[Res]` is the submodule of `K₀(R) × (K₀(R) ⊗ K₀(R))` spanned by the pairs of
the class of a module and an element to which the module is totally `[Res]`-related. -/
theorem isRes_iff_mem_span (y : ⨁ ν, K₀ c Q ν)
    (z : (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)) :
    K0.IsRes c Q y z ↔ (y, z) ∈ Submodule.span ℤ[T;T⁻¹]
      {p : (⨁ ν, K₀ c Q ν) × ((⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)) |
        ∃ (μ : Multiset I) (P : GradedModuleCatB (grading c Q μ))
          (hP : isFGProjective (grading c Q μ) P),
          p.1 = DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) μ (of P hP) ∧
            K0.IsTotalRes c Q μ P p.2} := by
  constructor
  · rintro ⟨n, μ, P, hP, w, a, hw, rfl, rfl⟩
    have h : ((∑ t, a t • DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (μ t)
        (of (P t) (hP t)), ∑ t, a t • w t) : (⨁ ν, K₀ c Q ν) ×
          ((⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν))) =
        ∑ t, a t • (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (μ t) (of (P t) (hP t)),
          w t) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        rfl
      · rw [Prod.snd_sum]
        rfl
    rw [h]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨μ t, P t, hP t, rfl, hw t⟩)
  · intro h
    obtain ⟨n, a, g, hg⟩ := Submodule.mem_span_set'.1 h
    choose μ P hP h1 h2 using fun t => (g t).2
    refine ⟨n, μ, P, hP, fun t => (g t).1.2, a, h2, ?_, ?_⟩
    · have h3 := congrArg Prod.fst hg
      rw [Prod.fst_sum] at h3
      exact h3.symm.trans (Finset.sum_congr rfl fun t _ => by rw [Prod.smul_fst, h1 t])
    · have h3 := congrArg Prod.snd hg
      rw [Prod.snd_sum] at h3
      exact h3.symm.trans (Finset.sum_congr rfl fun t _ => by rw [Prod.smul_snd])

/-- Property. `0` is `[Res]`-related to `0`: the empty combination. -/
theorem isRes_zero : K0.IsRes c Q 0 0 :=
  (isRes_iff_mem_span c Q 0 0).2 (Submodule.zero_mem _)

/-- Property. The relation `[Res]` is additive: it is extended linearly from the classes of
modules. -/
theorem IsRes.add {y y' : ⨁ ν, K₀ c Q ν}
    {z z' : (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsRes c Q y z)
    (h' : K0.IsRes c Q y' z') : K0.IsRes c Q (y + y') (z + z') :=
  (isRes_iff_mem_span c Q _ _).2
    (Submodule.add_mem _ ((isRes_iff_mem_span c Q y z).1 h) ((isRes_iff_mem_span c Q y' z').1 h'))

/-- Property. The relation `[Res]` is linear over `ℤ[q, q⁻¹]`: the coefficients multiply both
sides. -/
theorem IsRes.smul (r : ℤ[T;T⁻¹]) {y : ⨁ ν, K₀ c Q ν}
    {z : (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsRes c Q y z) :
    K0.IsRes c Q (r • y) (r • z) :=
  (isRes_iff_mem_span c Q _ _).2 (Submodule.smul_mem _ r ((isRes_iff_mem_span c Q y z).1 h))

end Linear

section Comul

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] [DecidableEq I]

/-- Link. Where the comultiplication `[Res]` of `KLRAlgebra.K0.IsComul` exists, the relation
`[Res]` is its graph: `y` and `z` are related exactly when `z = [Res] y`. So the relation is
the source's map wherever that map is defined. -/
theorem isRes_iff_of_isComul {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsComul c Q Δ)
    (y : ⨁ ν, K₀ c Q ν) (z : (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)) :
    K0.IsRes c Q y z ↔ z = Δ y := by
  constructor
  · rintro ⟨n, μ, P, hP, w, a, hw, rfl, rfl⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, (isTotalRes_iff_of_isComul c Q h (hP t) (w t)).1 (hw t)]
  · rintro rfl
    obtain ⟨n, μ, P, hP, a, rfl⟩ := exists_eq_sum_smul_lof_of c Q y
    refine ⟨n, μ, P, hP, fun t => Δ (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (μ t)
      (of (P t) (hP t))), a, fun t => (isTotalRes_iff_of_isComul c Q h (hP t) _).2 rfl, rfl, ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ => map_smul _ _ _

/-- Value. The relation is induced by the restriction functors, with `q^s [M] = [M{s}]`: where
`[Res]` is a map, if the restriction of a finitely generated graded projective module `P` over
`R(ν + ν')` is isomorphic to the direct sum of the shifted outer tensor products
`(M j ⊠ N j){s j}`, then every `z` related to `[P]` has the component `∑ⱼ q^{s j} [M j] ⊗ [N j]`
in `K₀(R(ν)) ⊗ K₀(R(ν'))`. -/
theorem IsRes.component_of_iso {Δ : (⨁ ν, K₀ c Q ν) →ₗ[ℤ[T;T⁻¹]]
    (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)} (h : K0.IsComul c Q Δ) {ν ν' : Multiset I}
    {P : GradedModuleCatB (grading c Q (ν + ν'))}
    (hP : isFGProjective (grading c Q (ν + ν')) P) {m : ℕ}
    {M : Fin m → GradedModuleCatB (grading c Q ν)}
    {N : Fin m → GradedModuleCatB (grading c Q ν')} {s : Fin m → ℤ}
    (hM : ∀ j, isFGProjective (grading c Q ν) (M j))
    (hN : ∀ j, isFGProjective (grading c Q ν') (N j))
    (e : (parabolicRes c Q ν ν').obj P ≅ ⨁ fun j => (outer (M j) (N j))⟦s j⟧)
    {z : (⨁ ν, K₀ c Q ν) ⊗[ℤ[T;T⁻¹]] (⨁ ν, K₀ c Q ν)}
    (hz : K0.IsRes c Q (DirectSum.lof ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) (ν + ν') (of P hP)) z) :
    TensorProduct.map (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν)
        (DirectSum.component ℤ[T;T⁻¹] (Multiset I) (K₀ c Q) ν') z =
      ∑ j, (T (s j) : ℤ[T;T⁻¹]) • ((of (M j) (hM j) : K₀ c Q ν) ⊗ₜ[ℤ[T;T⁻¹]]
        (of (N j) (hN j) : K₀ c Q ν')) := by
  rw [(isRes_iff_of_isComul c Q h _ _).1 hz, DirectSum.lof_eq_of,
    IsComul.component_of_iso c Q h hP (M := fun j => (M j).shift (s j)) hM hN
      (e ≪≫ biproduct.mapIso fun j => (outerShiftLeftIso (M j) (N j) (s j)).symm)]
  exact Finset.sum_congr rfl fun j _ => (T_smul_of_tmul_of (s j) (hM j) (hN j)).symm

end Comul

section Graph

variable {I : Type u} {k : Type v} [Field k] [DecidableEq I] (G : SimpleGraph I)

/-- Property. For the algebras of a graph over a field, the case of Khovanov and Lauda, the
relation `[Res]` is a map: every element of `K₀(R)` is related to exactly one element of
`K₀(R) ⊗ K₀(R)`. This is what the definition leaves owed, Proposition 2.19 of the source and
the Krull–Schmidt property. -/
theorem existsUnique_isRes_graph (y : ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) :
    ∃! z, K0.IsRes (graphForm G) (graphDatum (k := k) G) y z := by
  obtain ⟨Δ, h⟩ := exists_isComul_graph (k := k) G
  exact ⟨Δ y, (isRes_iff_of_isComul _ _ h y _).2 rfl, fun z hz =>
    (isRes_iff_of_isComul _ _ h y z).1 hz⟩

/-- Example. For a graph, `1` is `[Res]`-related to `1 ⊗ 1`. -/
theorem isRes_one_graph :
    K0.IsRes (graphForm G) (graphDatum (k := k) G) 1 (1 ⊗ₜ[ℤ[T;T⁻¹]] 1) := by
  obtain ⟨Δ, h⟩ := exists_isComul_graph (k := k) G
  exact (isRes_iff_of_isComul _ _ h _ _).2 (IsComul.map_one _ _ h).symm

/-- Example. For a vertex `i` of a graph, the class `[P_i]` of `R(i)` is `[Res]`-related to
`[P_i] ⊗ 1 + 1 ⊗ [P_i]`: the two splittings `i = i + 0 = 0 + i`. -/
theorem isRes_divClass_single_graph (i : I) :
    K0.IsRes (graphForm G) (graphDatum (k := k) G)
      (K0.divClass (graphForm G) (graphDatum G) [(i, 1)])
      (K0.divClass (graphForm G) (graphDatum G) [(i, 1)] ⊗ₜ[ℤ[T;T⁻¹]] 1 +
        1 ⊗ₜ[ℤ[T;T⁻¹]] K0.divClass (graphForm G) (graphDatum G) [(i, 1)]) := by
  obtain ⟨Δ, h⟩ := exists_isComul_graph (k := k) G
  exact (isRes_iff_of_isComul _ _ h _ _).2 (IsComul.map_divClass_single_graph G h i).symm

/-- Example. For two vertices `i`, `j` of a graph joined by an edge, the class `[P_i] [P_j]` is
`[Res]`-related to `[P_i] [P_j] ⊗ 1 + [P_i] ⊗ [P_j] + q [P_j] ⊗ [P_i] + 1 ⊗ [P_i] [P_j]`: the
four splittings of `i + j`, with the shift by `-(i · j) = 1` of the summand in which the two
strands cross. -/
theorem isRes_divClass_single_mul_single_graph {i j : I} (hadj : G.Adj i j) :
    K0.IsRes (graphForm G) (graphDatum (k := k) G)
      (K0.divClass (graphForm G) (graphDatum G) [(i, 1)] *
        K0.divClass (graphForm G) (graphDatum G) [(j, 1)])
      ((K0.divClass (graphForm G) (graphDatum G) [(i, 1)] *
          K0.divClass (graphForm G) (graphDatum G) [(j, 1)]) ⊗ₜ[ℤ[T;T⁻¹]] 1 +
        K0.divClass (graphForm G) (graphDatum G) [(i, 1)] ⊗ₜ[ℤ[T;T⁻¹]]
          K0.divClass (graphForm G) (graphDatum G) [(j, 1)] +
        (T 1 : ℤ[T;T⁻¹]) •
          (K0.divClass (graphForm G) (graphDatum G) [(j, 1)] ⊗ₜ[ℤ[T;T⁻¹]]
            K0.divClass (graphForm G) (graphDatum G) [(i, 1)]) +
        1 ⊗ₜ[ℤ[T;T⁻¹]] (K0.divClass (graphForm G) (graphDatum G) [(i, 1)] *
          K0.divClass (graphForm G) (graphDatum G) [(j, 1)])) := by
  obtain ⟨Δ, h⟩ := exists_isComul_graph (k := k) G
  exact (isRes_iff_of_isComul _ _ h _ _).2
    (IsComul.map_divClass_single_mul_single_graph G h hadj).symm

/-- Non-example. For a graph, `1` is not `[Res]`-related to `0`: the splitting `0 = 0 + 0`
counts. -/
theorem not_isRes_one_zero_graph :
    ¬ K0.IsRes (graphForm G) (graphDatum (k := k) G) 1 0 := by
  obtain ⟨Δ, h⟩ := exists_isComul_graph (k := k) G
  intro h0
  have h1 := ((isRes_iff_of_isComul _ _ h _ _).1 h0).trans (IsComul.map_one _ _ h)
  exact K0.lof_one_tmul_lof_one_ne_zero _ _ h1.symm

/-- Non-example. For a graph, `q · 1`, the class of `R(0){1}`, is not `[Res]`-related to
`1 ⊗ 1` but to `q (1 ⊗ 1)`: the coefficients in `ℤ[q, q⁻¹]` act on both sides. -/
theorem not_isRes_T_smul_one_graph :
    ¬ K0.IsRes (graphForm G) (graphDatum (k := k) G)
      ((T 1 : ℤ[T;T⁻¹]) • (1 : ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν))
      (1 ⊗ₜ[ℤ[T;T⁻¹]] 1) := by
  obtain ⟨Δ, h⟩ := exists_isComul_graph (k := k) G
  intro h0
  have h1 := (isRes_iff_of_isComul _ _ h _ _).1 h0
  rw [map_smul, IsComul.map_one _ _ h] at h1
  exact K0.T_smul_one_tmul_one_ne _ _ one_ne_zero h1.symm

end Graph

end KLRAlgebra.RestrictionRelationSanity
