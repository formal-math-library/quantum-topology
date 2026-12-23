/-
A vertex pattern with a prescribed rim.
-/
import Canon.Diagram.MoveBound.Proofs.WeightedPattern
import Canon.Other.Proofs.Lemmas.Manifold.NormalSurface.VertexBound
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.VertexVector

/-!
# A vertex pattern with a prescribed rim

Let `E` be edges on the boundary, each the only edge of `E` on some meridian.  A pattern with one
point on each edge of `E` and none on the other boundary edges is essential for these meridians,
and if those other edges are made heavier than the whole pattern, a lightest essential pattern has
the same rim.  It is connected and its coordinates are a minimal vertex solution, so they are at
most exponential in the number of tetrahedra.

## Main results

* `LowDimensionalTopology.exists_rim_vertex`.
-/

open Canon Canon.TetraComplex Canon.TetraComplex.Pattern

namespace LowDimensionalTopology

variable {X : Type*} [TopologicalSpace X] {T : Triangulation X}

open Classical in
/-- The coordinates of a connected acyclic reduced pattern which are a vertex, with a point on the
boundary, are at most exponential in the number of tetrahedra. -/
theorem coord_le_two_pow (hK : T.tetraComplex.IsPseudoManifold) {P : T.tetraComplex.Pattern}
    (hR : P.IsReduced) (hc : P.IsConnected) (ha : P.IsAcyclic)
    (hvv : T.tetraComplex.IsVertexVector P.coord) (hprim : T.tetraComplex.IsPrimitive P.coord)
    (hb : ∃ F x, P.IsIncidence F x ∧ (T.tetraComplex.tetsAt F).card = 1)
    {s U : Finset (Fin T.numVertices)} (hs : s ∈ T.tetraComplex.tets) (hU : U ∈ discParts s) :
    P.coord s U ≤ 2 ^ (7 * T.numTetrahedra) := by
  have hv := hR.isAdmissible_coord
  set Q := ofVector hK hv
  have hQR : Q.IsReduced := isReduced_ofVector hK hv
  have hcount : ∀ e ∈ T.tetraComplex.edges, Q.count e = P.count e := fun e he => by
    obtain ⟨t, ht, het, he2⟩ := T.tetraComplex.mem_edges.1 he
    rw [count_ofVector hK hv he, hv.edgeWeight_eq hK ht het he2, hR.count_eq_crossing ht het he2]
  have hpts : Q.pts.card = P.pts.card := by
    rw [card_pts_eq_sum_count, card_pts_eq_sum_count]
    exact Finset.sum_congr rfl hcount
  obtain ⟨F, x, hi, hF⟩ := hb
  obtain ⟨z, hz⟩ : ({z ∈ Q.pts | z.1 = x.1}).Nonempty := Finset.card_pos.1 <| by
    have he := P.mem_edges x hi.2.1
    show 0 < Q.count x.1
    rw [hcount x.1 he]
    exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hi.2.1, rfl⟩⟩
  obtain ⟨hzQ, hzx⟩ := Finset.mem_filter.1 hz
  have hiQ : Q.IsIncidence F z := ⟨hi.1, hzQ, hzx ▸ hi.2.2⟩
  have hQc : Q.IsConnected := hQR.isConnected_of_indecomposable ⟨z, hzQ⟩
    fun u u' hu _ hadd => hvv.eq_zero_or_eq_zero hprim hu fun t ht W hW =>
      (hadd t ht W hW).trans (coord_ofVector hK hv ht hW)
  have hχ : Q.eulerChar = P.eulerChar := by
    have harcs : Q.arcs.card = P.arcs.card := by
      have e₁ := two_mul_card_arcs Q
      have e₂ := two_mul_card_arcs P
      rw [Finset.sum_congr rfl fun e he => by rw [hcount e he]] at e₁
      omega
    rw [eulerChar, eulerChar, hpts, harcs]
    refine congrArg _ (Finset.sum_congr rfl fun t ht => congrArg Nat.cast ?_)
    rw [hQR.card_curvesIn ht, hR.card_curvesIn ht]
    exact Finset.sum_congr rfl fun W hW => coord_ofVector hK hv ht hW
  have hQa : Q.IsAcyclic := (hQc.isAcyclic_iff_eulerChar_eq_one hK ⟨F, z, hiQ, hF⟩).2
    (hχ.trans ((hc.isAcyclic_iff_eulerChar_eq_one hK ⟨F, x, hi, hF⟩).1 ha))
  exact ((Triangulation.isMinimalVertexSolution_onDiscTypes hK hv hvv hQa hQc
    ⟨F, z, hiQ, hF⟩).le_two_pow_and_size_le T (Triangulation.discType hs hU)).1

/-- If an acyclic pattern has one point on each edge of `E` and none on the other boundary edges,
and each edge of `E` is the only one of `E` on some meridian, then a reduced connected acyclic
pattern with this rim has coordinates at most exponential in the number of tetrahedra. -/
theorem exists_rim_vertex (hK : T.tetraComplex.IsPseudoManifold)
    {ε : Finset (Fin T.numVertices) → ZMod 2} (hε : T.tetraComplex.IsOrientation ε)
    (hex : T.tetraComplex.IsExact) {M : Finset (Finset (Finset (Fin T.numVertices)))}
    (hM : T.tetraComplex.HasEqualParity M) (hne : M.Nonempty)
    {E : Finset (Finset (Fin T.numVertices))}
    (honce : ∀ μ ∈ M, (μ ∩ E).card = 1) (hcover : ∀ e ∈ E, ∃ μ ∈ M, e ∈ μ)
    {P₀ : T.tetraComplex.Pattern} (hP₀ : P₀.IsAcyclic) (hin : ∀ e ∈ E, P₀.count e = 1)
    (hout : ∀ e, T.tetraComplex.IsBoundaryEdge e → e ∉ E → P₀.count e = 0) :
    ∃ P : T.tetraComplex.Pattern, P.IsReduced ∧ P.IsConnected ∧ P.IsAcyclic ∧
      (∀ e ∈ E, P.count e = 1) ∧
      (∀ e, T.tetraComplex.IsBoundaryEdge e → e ∉ E → P.count e = 0) ∧
      ∀ s ∈ T.tetraComplex.tets, ∀ U ∈ discParts s, P.coord s U ≤ 2 ^ (7 * T.numTetrahedra) := by
  classical
  have hbe : ∀ μ ∈ M, ∀ e ∈ μ, T.tetraComplex.IsBoundaryEdge e := fun μ hμ e he => by
    obtain ⟨F, hF, hF1⟩ := hM.isBoundaryEdge μ hμ e he
    exact ⟨F, hF, (Finset.mem_filter.1 hF).1, hF1⟩
  have hon : ∀ Q : T.tetraComplex.Pattern,
      (∀ e, T.tetraComplex.IsBoundaryEdge e → e ∉ E → Q.count e = 0) →
      ∀ μ ∈ M, Q.countOn μ = ∑ e ∈ μ ∩ E, Q.count e := fun Q h0 μ hμ => by
    rw [countOn_eq_sum_count]
    exact (Finset.sum_subset Finset.inter_subset_left fun e he hne' =>
      h0 e (hbe μ hμ e he) fun hE => hne' (Finset.mem_inter.2 ⟨he, hE⟩)).symm
  have hP₀M : ∀ μ ∈ M, P₀.countOn μ = 1 := fun μ hμ => by
    rw [hon P₀ hout μ hμ, Finset.sum_congr rfl fun e he => hin e (Finset.mem_inter.1 he).2,
      ← Finset.card_eq_sum_ones, honce μ hμ]
  -- the other boundary edges weigh more than all of the given pattern
  let N := edgeWeighted (fun _ => 1) P₀
  let w : Finset (Fin T.numVertices) → ℕ := fun e =>
    if T.tetraComplex.IsBoundaryEdge e ∧ e ∉ E then N + 1 else 1
  have hw : ∀ e ∈ T.tetraComplex.edges, 0 < w e := fun e _ => by
    simp only [w]
    split_ifs <;> omega
  obtain ⟨P, hP, hR, hc, hvv, hprim⟩ := exists_lightest_isVertexVector (U := M) hw hK hε hex hM hne
    ⟨P₀, hP₀, fun μ hμ => by rw [hP₀M μ hμ, Nat.cast_one], fun μ hμ _ => hP₀M μ hμ⟩
  have hout' : ∀ e, T.tetraComplex.IsBoundaryEdge e → e ∉ E → P.count e = 0 := fun e hb he => by
    by_contra h0
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
    have heK : e ∈ T.tetraComplex.edges :=
      (Finset.mem_filter.1 hx).2 ▸ P.mem_edges x (Finset.mem_filter.1 hx).1
    have h₁ : edgeWeighted w P ≤ edgeWeighted w P₀ :=
      (hP.2 P₀ ⟨hP₀, fun μ hμ => by rw [hP₀M μ hμ, Nat.cast_one], fun μ hμ _ => hP₀M μ hμ⟩).1
    have h₂ : edgeWeighted w P₀ = N := Finset.sum_congr rfl fun f _ => by
      by_cases hf : T.tetraComplex.IsBoundaryEdge f ∧ f ∉ E
      · simp [hout f hf.1 hf.2]
      · simp only [w, if_neg hf]
    have h₃ : w e * P.count e ≤ edgeWeighted w P :=
      Finset.single_le_sum (f := fun f => w f * P.count f) (fun _ _ => Nat.zero_le _) heK
    have h₄ : N + 1 ≤ w e * P.count e := by
      simp only [w, if_pos (And.intro hb he)]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0)
    omega
  refine ⟨P, hR, hc, hP.1.isAcyclic, fun e he => ?_, hout', fun s hs U hU =>
    coord_le_two_pow hK hR hc hP.1.isAcyclic hvv hprim
      (hP.1.exists_boundary_incidence hM hne) hs hU⟩
  obtain ⟨μ, hμ, heμ⟩ := hcover e he
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (honce μ hμ)
  obtain rfl : e = a := Finset.mem_singleton.1 (ha ▸ Finset.mem_inter.2 ⟨heμ, he⟩)
  rw [← hP.1.single μ hμ hμ, hon P hout' μ hμ, ha, Finset.sum_singleton]

end LowDimensionalTopology
