/-
The boundary tori of a manifold with cusped hyperbolic interior and the cusps of the interior.
-/
import Canon.Bridge.Proofs.Hyperbolic.EndSlope
import Canon.Lemmas.Manifold3.BoundaryTori
import Canon.Manifold3.BoundarySlope
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary

/-!
# Boundary tori and cusps

Let `X`, with a complete hyperbolic structure and a basis of its cusps, be the interior of a
3-manifold `N` with boundary tori. Each torus has a collar, whose end is at one cusp, different
tori at different cusps. So the tori correspond to the cusps when `N` is compact or there are as
many tori as cusps, and `N` is then compact; the curves `u ↦ (u ^ p, u ^ q)` on the tori have the
slopes `(p, q)` with respect to a basis of the same cusps.

## Main definitions

* `Hyperbolic.CompleteStructure.IsEndOfTorus`: the end of a boundary torus, its cusp and the
  elements that the coordinate circles represent.

## Main results

* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_isEndOfTorus`: every boundary torus has
  such an end.
* `Hyperbolic.CompleteStructure.IsEndOfTorus.ne_of_disjoint`: disjoint tori have different cusps.
* `Hyperbolic.CompleteStructure.IsEndOfTorus.eq_of_represents`: a curve on a torus represents
  nontrivial elements of the group of its cusp only.
* `Hyperbolic.CompleteStructure.CuspBasis.exists_equiv_boundaryTori`: the bijection of tori and
  cusps, the compactness of the manifold and the basis in which the marked curves have their slopes.
-/

noncomputable section

open Set Matrix Topology
open scoped Manifold ContDiff

namespace Hyperbolic

namespace CompleteStructure

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] {S : CompleteStructure X} {k : ℕ}

/-- The end `e` of the boundary torus `τ` of a manifold with interior `X` is at the cusp `i`, and
the coordinate circles of the torus represent the generators `M` and `L` of the group of this
cusp. -/
structure IsEndOfTorus (m l : Fin k → S.Γ) (g : Fin k → SpecialLinearGroup (Fin 2) ℂ)
    (ι : X → N) (τ : Circle × Circle → N) (i : Fin k) (e : (Circle × Circle) × ℝ → X)
    (M L : S.Γ) : Prop where
  /-- The map is a torus end. -/
  isTorusEnd : Manifold3.IsTorusEnd e
  /-- The end is at the cusp. -/
  isEndAtCusp : S.IsEndAtCusp (g i) e
  /-- The parts of the end above the levels are traces of open neighbourhoods of the torus. -/
  exists_open : ∀ t, ∃ W, IsOpen W ∧ range τ ⊆ W ∧ ι ⁻¹' W = e '' {q | t < q.2}
  /-- The parts of the end above the levels lie, with the torus, in compact sets. -/
  exists_compact : ∀ t, ∃ K, IsCompact K ∧ range τ ⊆ K ∧ ι '' (e '' {q | t < q.2}) ⊆ K
  /-- The end converges to the torus. -/
  exists_subset : ∀ V, IsOpen V → range τ ⊆ V → ∃ t, ι '' (e '' {q | t < q.2}) ⊆ V
  /-- The two translations generate the group of the cusp. -/
  closure_eq : Subgroup.closure
      {(M : UpperHalfSpace ≃ᵢ UpperHalfSpace), (L : UpperHalfSpace ≃ᵢ UpperHalfSpace)} =
    Subgroup.closure
      {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  /-- A curve on the torus represents the element with its two winding numbers as exponents. -/
  represents : ∀ (κ : C(Circle, Circle × Circle)) (v : C(unitInterval, ℝ × ℝ)) (p q : ℤ),
    (∀ s : unitInterval, κ (Circle.exp (2 * Real.pi * s)) =
      (Circle.exp (2 * Real.pi * (v s).1), Circle.exp (2 * Real.pi * (v s).2))) →
    v 1 = ((v 0).1 + p, (v 0).2 + q) → S.Represents ι (fun u => τ (κ u)) (M ^ p * L ^ q)

variable {m l : Fin k → S.Γ} {g : Fin k → SpecialLinearGroup (Fin 2) ℂ} {a b : Fin k → ℂ}
  {ι : X → N}

/-- Every embedded torus in the boundary has an end at one of the cusps. -/
theorem IsCuspCoordinates.exists_isEndOfTorus (h : S.IsCuspCoordinates m l g a b)
    (hN : TopManifold.IsTopologicalManifold 3 N) (hι : IsEmbedding ι)
    (hr : range ι = (TopManifold.boundary 3 N)ᶜ) {τ : Circle × Circle → N} (hτ : IsEmbedding τ)
    (hsub : range τ ⊆ TopManifold.boundary 3 N) :
    ∃ i e M L, IsEndOfTorus m l g ι τ i e M L := by
  have : T2Space N := hN.toOther.t2Space
  obtain ⟨c, hc, hc0, hcb⟩ := Manifold3.exists_collar_of_torus hN hτ hsub
  obtain ⟨e, he, hce⟩ := Manifold3.exists_isTorusEnd_of_collar hι hr hc hcb
  obtain ⟨i, hi⟩ := h.exists_isEndAtCusp he
  obtain ⟨F, t₀, M, L, hproj, hequiv, -, hgen⟩ := h.exists_lift he hi
  refine ⟨i, e, M, L, he, hi, fun t => ?_, fun t => ?_, fun V hV hτV => ?_, hgen,
    fun κ v p q hv hv1 => represents_of_torus_path hc.continuous hc0 hce hproj hequiv κ hv hv1⟩
  · refine ⟨c '' {q | (q.2 : ℝ) < Manifold3.collarHeight t}, hc.isOpenMap _
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const), ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨(x, ⟨0, le_rfl, one_pos⟩), Manifold3.collarHeight_pos t, hc0 x⟩
    · ext x
      constructor
      · rintro ⟨q, hq, hqx⟩
        have hpos : 0 < (q.2 : ℝ) := lt_of_le_of_ne q.2.2.1 fun h0 =>
          hr.subset ⟨x, rfl⟩ (hqx ▸ (hcb q).2 h0.symm)
        have heq := Manifold3.collarHeight_log hpos
        refine ⟨(q.1, Real.log ((q.2 : ℝ)⁻¹ - 1)), ?_, hι.injective ?_⟩
        · show t < Real.log ((q.2 : ℝ)⁻¹ - 1)
          by_contra hle
          have := Manifold3.collarHeight_le_iff.2 (not_lt.1 hle)
          rw [heq] at this
          exact absurd (lt_of_lt_of_le (show (q.2 : ℝ) < _ from hq) this) (lt_irrefl _)
        · rw [hce, heq]
          exact hqx
      · rintro ⟨q, hq, rfl⟩
        refine ⟨(q.1, Manifold3.collarHeight q.2), ?_, (hce q).symm⟩
        show (Manifold3.collarHeight q.2 : ℝ) < Manifold3.collarHeight t
        by_contra hle
        exact absurd (show t < q.2 from hq)
          (not_lt.2 (Manifold3.collarHeight_le_iff.1 (not_lt.1 hle)))
  · refine ⟨c '' (univ ×ˢ {r : Ico (0 : ℝ) 1 | (r : ℝ) ≤ Manifold3.collarHeight t}),
      (isCompact_univ.prod ?_).image hc.continuous, ?_, ?_⟩
    · rw [IsEmbedding.subtypeVal.isCompact_iff]
      have : ((↑) : Ico (0 : ℝ) 1 → ℝ) '' {r | (r : ℝ) ≤ Manifold3.collarHeight t} =
          Icc (0 : ℝ) (Manifold3.collarHeight t) := by
        ext r
        constructor
        · rintro ⟨r, hr', rfl⟩
          exact ⟨r.2.1, hr'⟩
        · intro hr'
          exact ⟨⟨r, hr'.1, hr'.2.trans_lt (Manifold3.collarHeight t).2.2⟩, hr'.2, rfl⟩
      rw [this]
      exact isCompact_Icc
    · rintro _ ⟨x, rfl⟩
      exact ⟨(x, ⟨0, le_rfl, one_pos⟩), ⟨trivial, (Manifold3.collarHeight_pos t).le⟩, hc0 x⟩
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨(q.1, Manifold3.collarHeight q.2),
        ⟨trivial, Manifold3.collarHeight_le_iff.2 (le_of_lt (show t < q.2 from hq))⟩, (hce q).symm⟩
  · obtain ⟨u, w, -, hw, hu, h0w, huw⟩ := generalized_tube_lemma
      (isCompact_univ (X := Circle × Circle))
      (isCompact_singleton (x := (⟨0, le_rfl, one_pos⟩ : Ico (0 : ℝ) 1)))
      (hV.preimage hc.continuous)
      (fun q hq => by
        obtain ⟨-, hq2⟩ := hq
        rw [mem_singleton_iff] at hq2
        show c (q.1, q.2) ∈ V
        rw [hq2, hc0]
        exact hτV (mem_range_self _))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hw _ (h0w rfl)
    refine ⟨ε⁻¹, ?_⟩
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [hce]
    refine huw ⟨hu trivial, hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero,
      abs_of_pos (Manifold3.collarHeight_pos _)]
    refine inv_lt_of_inv_lt₀ hε ?_
    have h1 : ε⁻¹ < q.2 := hq
    linarith [Real.add_one_le_exp q.2]

namespace IsEndOfTorus

variable {τ τ' : Circle × Circle → N} {i i' : Fin k} {e e' : (Circle × Circle) × ℝ → X}
  {M L M' L' : S.Γ}

/-- Disjoint tori have their ends at different cusps. -/
theorem ne_of_disjoint [T2Space N] (he : IsEndOfTorus m l g ι τ i e M L)
    (he' : IsEndOfTorus m l g ι τ' i' e' M' L') (hτ : Continuous τ) (hτ' : Continuous τ')
    (hd : Disjoint (range τ) (range τ')) : i ≠ i' := by
  rintro rfl
  obtain ⟨V, V', hV, hV', hτV, hτV', hVV'⟩ :=
    SeparatedNhds.of_isCompact_isCompact (isCompact_range hτ) (isCompact_range hτ') hd
  obtain ⟨t, ht⟩ := he.exists_subset V hV hτV
  obtain ⟨t', ht'⟩ := he'.exists_subset V' hV' hτV'
  obtain ⟨T, -, hT⟩ := he.isEndAtCusp.exists_cusp_subset t
  obtain ⟨T', -, hT'⟩ := he'.isEndAtCusp.exists_cusp_subset t'
  set p : UpperHalfSpace := UpperHalfSpace.mk 0 (max (max T T') 0 + 1) (by positivity)
  have hp : max (max T T') 0 < p.t := lt_add_one _
  rw [max_lt_iff, max_lt_iff] at hp
  exact disjoint_left.1 hVV' (ht ⟨_, hT ⟨_, ⟨p, hp.1.1, rfl⟩, rfl⟩, rfl⟩)
    (ht' ⟨_, hT' ⟨_, ⟨p, hp.1.2, rfl⟩, rfl⟩, rfl⟩)

/-- The curve `u ↦ (u ^ p, u ^ q)` on the torus represents `M ^ p * L ^ q`. -/
theorem represents_zpow (he : IsEndOfTorus m l g ι τ i e M L) (p q : ℤ) :
    S.Represents ι (fun u => τ (u ^ p, u ^ q)) (M ^ p * L ^ q) :=
  he.represents ⟨fun u => (u ^ p, u ^ q), by fun_prop⟩
    ⟨fun s => (p * (s : ℝ), q * (s : ℝ)), by fun_prop⟩ p q
    (fun s => by simp [exp_two_pi_mul_intCast_mul]) (by simp)

/-- Every closed curve on the torus represents an element of the group of its cusp. -/
theorem exists_represents (he : IsEndOfTorus m l g ι τ i e M L) (hτ : IsEmbedding τ)
    {κ : Circle → N} (hκ : Continuous κ) (hκτ : range κ ⊆ range τ) :
    ∃ γ : S.Γ, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ Subgroup.closure
        {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} ∧
      S.Represents ι κ γ := by
  choose κ' hκ' using fun u => hκτ (mem_range_self u)
  have hκ'c : Continuous κ' := hτ.isInducing.continuous_iff.2 (by
    rw [show τ ∘ κ' = κ from funext hκ']; exact hκ)
  obtain ⟨v, p, q, hv, hv1⟩ := exists_plane_lift ⟨κ', hκ'c⟩
  have h := he.represents ⟨κ', hκ'c⟩ v p q hv hv1
  simp only [ContinuousMap.coe_mk, hκ'] at h
  refine ⟨_, ?_, h⟩
  rw [← he.closure_eq, Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow]
  set G : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    {(M : UpperHalfSpace ≃ᵢ UpperHalfSpace), (L : UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  exact Subgroup.mul_mem _
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (k := G) (mem_insert _ _)) p)
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (k := G) (mem_insert_of_mem _ rfl)) q)

/-- A curve on the torus that represents a nontrivial element of the group of some cusp shows that
this is the cusp of the torus. -/
theorem eq_of_represents [T2Space N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) 1 N] (he : IsEndOfTorus m l g ι τ i e M L)
    (h : S.IsCuspCoordinates m l g a b) (hι : IsEmbedding ι)
    (hr : range ι = (𝓡∂ 3).interior N) (hτ : IsEmbedding τ) {κ : Circle → N}
    (hκ : Continuous κ) (hκτ : range κ ⊆ range τ) {j : Fin k} {γ : S.Γ}
    (hγ : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ Subgroup.closure
      {(m j : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l j : UpperHalfSpace ≃ᵢ UpperHalfSpace)})
    (hne : γ ≠ 1) (hrep : S.Represents ι κ γ) : j = i := by
  obtain ⟨γ', hγ', hrep'⟩ := he.exists_represents hτ hκ hκτ
  obtain ⟨δ, hδ, heq⟩ := hrep.exists_mul_eq_mul hι hr hrep'
  exact (h.eq_of_mul_eq_mul hγ hγ' (fun h1 => hne (Subtype.ext h1)) hδ heq).1

end IsEndOfTorus

/-- Coordinates of cusps give the conditions on the generators of a cusp. -/
theorem IsCuspCoordinates.isCuspGenerators (h : S.IsCuspCoordinates m l g a b) (i : Fin k) :
    S.IsCuspGenerators (m i) (l i) :=
  ⟨g i, a i, b i, h.linearIndependent i, h.shift_meridian i, h.shift_longitude i,
    fun γ hγ hne => (h.eq_of_nonempty i i γ hγ hne).2⟩

/-- Elements that generate the groups of the cusps, in some numbering, form a basis of the
cusps. -/
theorem IsCuspCoordinates.exists_cuspBasis_of_closure_eq (h : S.IsCuspCoordinates m l g a b)
    {n : ℕ} (σ : Fin n ≃ Fin k) {M L : Fin n → S.Γ}
    (hgen : ∀ j, Subgroup.closure
        {(M j : UpperHalfSpace ≃ᵢ UpperHalfSpace), (L j : UpperHalfSpace ≃ᵢ UpperHalfSpace)} =
      Subgroup.closure
        {(m (σ j) : UpperHalfSpace ≃ᵢ UpperHalfSpace),
          (l (σ j) : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) :
    ∃ c : S.CuspBasis n, c.meridian = M ∧ c.longitude = L ∧
      ∃ a' b', S.IsCuspCoordinates M L (g ∘ σ) a' b' := by
  have hmem : ∀ j, (M j : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ Subgroup.closure
        {(m (σ j) : UpperHalfSpace ≃ᵢ UpperHalfSpace),
          (l (σ j) : UpperHalfSpace ≃ᵢ UpperHalfSpace)} ∧
      (L j : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ Subgroup.closure
        {(m (σ j) : UpperHalfSpace ≃ᵢ UpperHalfSpace),
          (l (σ j) : UpperHalfSpace ≃ᵢ UpperHalfSpace)} := by
    intro j
    set G : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
      {(M j : UpperHalfSpace ≃ᵢ UpperHalfSpace), (L j : UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    rw [← hgen j]
    exact ⟨Subgroup.subset_closure (k := G) (mem_insert _ _),
      Subgroup.subset_closure (k := G) (mem_insert_of_mem _ rfl)⟩
  choose a' ha' using fun j =>
    exists_shift_of_mem_closure (h.shift_meridian (σ j)) (h.shift_longitude (σ j)) (hmem j).1
  choose b' hb' using fun j =>
    exists_shift_of_mem_closure (h.shift_meridian (σ j)) (h.shift_longitude (σ j)) (hmem j).2
  -- the old vectors are combinations of the new ones
  have hcomb : ∀ j (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w : ℂ),
      γ ∈ Subgroup.closure
        {(M j : UpperHalfSpace ≃ᵢ UpperHalfSpace), (L j : UpperHalfSpace ≃ᵢ UpperHalfSpace)} →
      (∀ p, γ (g (σ j) • p) = g (σ j) • UpperHalfSpace.shift w p) →
      w ∈ Submodule.span ℝ (range ![a' j, b' j]) := by
    intro j γ w hγ hw
    obtain ⟨x, y, rfl⟩ := (mem_closure_pair_iff_exists_zpow_mul_zpow (ha' j) (hb' j)).1 hγ
    set p₀ : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
    have e1 := smul_left_cancel (g (σ j))
      ((hw p₀).symm.trans (zpow_mul_zpow_apply_smul (ha' j) (hb' j) x y p₀))
    have e2 : w = x * a' j + y * b' j := by
      simpa [p₀, UpperHalfSpace.shift] using congrArg UpperHalfSpace.z e1
    rw [e2, range_cons, range_cons, range_empty, union_empty, singleton_union,
      Submodule.mem_span_pair]
    exact ⟨x, y, by simp⟩
  have hli : ∀ j, LinearIndependent ℝ ![a' j, b' j] := by
    intro j
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
    have htop := (h.linearIndependent (σ j)).span_eq_top_of_card_eq_finrank (by simp)
    rw [← htop, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    set G : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
      {(m (σ j) : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l (σ j) : UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    fin_cases n
    · exact hcomb j _ _ (hgen j ▸ Subgroup.subset_closure (k := G) (mem_insert _ _))
        (h.shift_meridian (σ j))
    · exact hcomb j _ _ (hgen j ▸ Subgroup.subset_closure (k := G) (mem_insert_of_mem _ rfl))
        (h.shift_longitude (σ j))
  have hcoord : S.IsCuspCoordinates M L (g ∘ σ) a' b' := by
    refine ⟨hli, ha', hb', fun i j γ hγ hne => ?_, ?_⟩
    · obtain ⟨hij, hmem'⟩ := h.eq_of_nonempty (σ i) (σ j) γ hγ hne
      exact ⟨σ.injective hij, (hgen i).symm ▸ hmem'⟩
    · obtain ⟨K, hK, hcov⟩ := h.exists_cover
      refine ⟨K, hK, fun p => ?_⟩
      obtain ⟨γ, hγ, hp⟩ := hcov p
      refine ⟨γ, hγ, hp.imp_right fun hp => ?_⟩
      rw [← σ.surjective.iUnion_comp (fun i => horoball (g i))] at hp
      exact hp
  exact ⟨⟨M, L, g ∘ σ, a', b', hli, ha', hb', hcoord.eq_of_nonempty, hcoord.exists_cover⟩, rfl,
    rfl, a', b', hcoord⟩

/-- The boundary tori of a manifold with interior `X` correspond to the cusps when the manifold is
compact or has as many tori as there are cusps. It is then compact, and there is a basis of the
cusps, generating the same groups, in which the curve `u ↦ (u ^ p, u ^ q)` on each torus has slope
`(p, q)`. A curve on a torus that has a nonzero slope at some cusp is on the torus of this
cusp. -/
theorem CuspBasis.exists_equiv_boundaryTori {n : ℕ} (c : S.CuspBasis n) [T2Space N]
    [SecondCountableTopology N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (T : Manifold3.BoundaryTori N k) (hι : IsEmbedding ι) (hr : range ι = (𝓡∂ 3).interior N)
    (hcn : CompactSpace N ∨ n = k) :
    CompactSpace N ∧ ∃ (σ : Fin k ≃ Fin n) (c' : S.CuspBasis k),
      (∀ j, Subgroup.closure {(c'.meridian j : UpperHalfSpace ≃ᵢ UpperHalfSpace),
          (c'.longitude j : UpperHalfSpace ≃ᵢ UpperHalfSpace)} =
        Subgroup.closure {(c.meridian (σ j) : UpperHalfSpace ≃ᵢ UpperHalfSpace),
          (c.longitude (σ j) : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) ∧
      (∀ j p q, S.HasSlope ι (T.curve j p q) (c'.meridian j) (c'.longitude j) p q) ∧
      ∀ j i (κ : Circle → N), Continuous κ → range κ ⊆ range (T.torus j) → ∀ p q : ℤ,
        (p ≠ 0 ∨ q ≠ 0) → S.HasSlope ι κ (c.meridian i) (c.longitude i) p q → i = σ j := by
  obtain ⟨g, a, b, h⟩ := c.isCuspBasis.exists_isCuspCoordinates
  have : IsManifold (𝓡∂ 3) 1 N := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hN : TopManifold.IsTopologicalManifold 3 N :=
    TopManifold.isTopologicalManifold_of_forall_exists_chart fun x =>
      ⟨chartAt _ x, mem_chart_source _ x⟩
  have hb : TopManifold.boundary 3 N = (𝓡∂ 3).boundary N := TopManifold.boundary_eq_modelBoundary
  have hr' : range ι = (TopManifold.boundary 3 N)ᶜ := by
    rw [hr, hb, ModelWithCorners.compl_boundary]
  have hsub : ∀ j, range (T.torus j) ⊆ TopManifold.boundary 3 N := fun j => by
    rw [hb, ← T.iUnion_range]
    exact subset_iUnion (fun j => range (T.torus j)) j
  choose σ e M L he using fun j => h.exists_isEndOfTorus hN hι hr' (T.isEmbedding j) (hsub j)
  have hinj : Function.Injective σ := fun j j' hjj' => by
    by_contra hne
    exact (he j).ne_of_disjoint (he j') (T.isEmbedding j).continuous (T.isEmbedding j').continuous
      (T.disjoint hne) hjj'
  have hbij : Function.Bijective σ := by
    rcases hcn with hcpt | rfl
    · refine ⟨hinj, fun i => ?_⟩
      by_contra hi
      push Not at hi
      choose t ht using fun j => (he j).isEndAtCusp.exists_end_subset 1 le_rfl
      choose W hWo hWτ hWe using fun j => (he j).exists_open (t j)
      have hsubr : (⋃ j, W j)ᶜ ⊆ range ι := by
        intro y hy
        rw [hr', mem_compl_iff, hb, ← T.iUnion_range, mem_iUnion]
        rintro ⟨j, hj⟩
        exact hy (mem_iUnion.2 ⟨j, hWτ j hj⟩)
      have hcomp : IsCompact (ι ⁻¹' (⋃ j, W j)ᶜ) :=
        hι.isInducing.isCompact_preimage' (isOpen_iUnion hWo).isClosed_compl.isCompact hsubr
      obtain ⟨R, hR, hRd⟩ := h.exists_forall_disjoint_deepCusp hcomp
      set p : UpperHalfSpace := UpperHalfSpace.mk 0 (R + 1) (by linarith)
      have hp : S.proj (g i • p) ∈ S.deepCusp (g i) R := ⟨_, ⟨p, lt_add_one R, rfl⟩, rfl⟩
      have hW := disjoint_left.1 (hRd i) hp
      rw [mem_preimage, notMem_compl_iff, mem_iUnion] at hW
      obtain ⟨j, hj⟩ := hW
      have hj' : S.proj (g i • p) ∈ e j '' {q | t j < q.2} := hWe j ▸ hj
      exact disjoint_left.1 (h.disjoint_deepCusp (fun hij => hi j hij.symm) hR le_rfl) hp
        (ht j hj')
    · exact Finite.injective_iff_bijective.1 hinj
  refine ⟨?_, Equiv.ofBijective σ hbij, ?_⟩
  · choose R hR1 hR using fun j => (he j).isEndAtCusp.exists_cusp_subset 0
    choose K hK hKτ hKe using fun j => (he j).exists_compact 0
    obtain ⟨B, hB⟩ := (finite_range R).bddAbove
    refine ⟨((h.isCompact_compl_iUnion_deepCusp B).image hι.continuous |>.union
      (isCompact_iUnion hK)).of_isClosed_subset isClosed_univ fun y _ => ?_⟩
    by_cases hy : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hy
      by_cases hx : x ∈ ⋃ i, S.deepCusp (g i) B
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        obtain ⟨j, rfl⟩ := hbij.2 i
        exact Or.inr (mem_iUnion.2 ⟨j, hKe j ⟨x, hR j
          (S.deepCusp_subset_deepCusp _ (hB ⟨j, rfl⟩) hi), rfl⟩⟩)
      · exact Or.inl ⟨x, hx, rfl⟩
    · rw [hr', notMem_compl_iff, hb, ← T.iUnion_range, mem_iUnion] at hy
      obtain ⟨j, hj⟩ := hy
      exact Or.inr (mem_iUnion.2 ⟨j, hKτ j hj⟩)
  · obtain ⟨c', rfl, rfl, a', b', h'⟩ :=
      h.exists_cuspBasis_of_closure_eq (Equiv.ofBijective σ hbij) fun j => (he j).closure_eq
    refine ⟨c', fun j => (he j).closure_eq, fun j p q =>
      ⟨hN, hι, hr, h'.isCuspGenerators j, T.torus j, T.isEmbedding j, ?_,
        (he j).represents_zpow, ⟨fun u => (u ^ p, u ^ q), by fun_prop⟩, fun _ => rfl,
        ContinuousMap.Homotopic.refl _⟩, ?_⟩
    · -- the torus is the boundary component of each of its points
      have hy : T.curve j p q 1 ∈ range (T.torus j) := mem_range_self _
      have hsubj : range (T.torus j) ⊆ (𝓡∂ 3).boundary N := hb ▸ hsub j
      refine Subset.antisymm ((isPreconnected_range (T.isEmbedding j).continuous
        ).subset_connectedComponentIn hy hsubj) ?_
      have hmem := mem_connectedComponentIn (hsubj hy)
      obtain ⟨j', hj'⟩ := Manifold3.exists_subset_of_subset_iUnion_of_isClosed
        isPreconnected_connectedComponentIn ⟨_, hmem⟩
        (U := fun j => range (T.torus j))
        (fun j => (isCompact_range (T.isEmbedding j).continuous).isClosed) T.disjoint
        ((connectedComponentIn_subset _ _).trans T.iUnion_range.symm.subset)
      have hjj : j' = j := by
        by_contra hne
        exact disjoint_left.1 (T.disjoint hne) (hj' hmem) hy
      exact hjj ▸ hj'
    rintro j i κ hκ hκτ p q hpq hs
    have hrep := hs.represents
    set G : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
      {(c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace),
        (c.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace)}
      with hG
    refine (he j).eq_of_represents h hι hr (T.isEmbedding j) hκ hκτ ?_ (fun h1 => ?_) hrep
    · rw [Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow, ← hG]
      exact Subgroup.mul_mem _
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (k := G) (mem_insert _ _)) p)
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (k := G) (mem_insert_of_mem _ rfl)) q)
    · have h2 := congrArg Subtype.val h1
      rw [Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow, Subgroup.coe_one] at h2
      obtain ⟨hp0, hq0⟩ := (zpow_mul_zpow_eq_iff (h.shift_meridian i) (h.shift_longitude i)
        (h.linearIndependent i) (x' := 0) (y' := 0)).1 (h2.trans (by simp))
      exact hpq.elim (fun hh => hh hp0) fun hh => hh hq0

end CompleteStructure

end Hyperbolic
