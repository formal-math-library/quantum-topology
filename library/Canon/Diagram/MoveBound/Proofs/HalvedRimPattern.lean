/-
A pattern on the standard rim of the exterior of a grid diagram of the trivial knot.
-/
import Canon.Diagram.MoveBound.Proofs.BandDisc
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Longitude
import Canon.Diagram.MoveBound.Proofs.HalvedCorridor
import Canon.Diagram.MoveBound.Proofs.HalvedNull

/-!
# A pattern on the standard rim

The longitude crosses edges of the standard rim only.  The polygon through the midpoints of these
edges runs in the boundary off all other boundary edges, is homotopic in the exterior to the
polygon through the vertices of the longitude, and turns once for the station cochain.  If it is
trivial in the exterior, a disc in the band gives an acyclic pattern with one point on each edge of
the rim and none on the other boundary edges.

## Main results

* `LowDimensionalTopology.GridJoin.exists_pattern_rim`: for a grid diagram of the trivial knot and a rim
  without twist, some acyclic pattern meets each edge of the rim once and no other boundary edge.

This file contains auxiliary lemmas only.
-/

open Finset Canon
open scoped Real

noncomputable section

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n} {R : Matching.Rim n}

/-- The middle of two vertices of the exterior. -/
def edgeMiddle (v w : Fin (exterior G).numVertices) : Fin (exterior G).numVertices → ℝ :=
  (1 / 2 : ℝ) • Pi.single v (1 : ℝ) + (1 / 2 : ℝ) • Pi.single w 1

/-- The middle of two vertices of a face lies in its simplex. -/
theorem edgeMiddle_mem {t : Finset (Fin (exterior G).numVertices)}
    {v w : Fin (exterior G).numVertices} (hv : v ∈ t) (hw : w ∈ t) :
    edgeMiddle v w ∈ closedSimplex t := by
  have hmem : ∀ c ∈ t, (Pi.single c 1 : Fin (exterior G).numVertices → ℝ) ∈ closedSimplex t :=
    fun c hc => ⟨single_mem_stdSimplex ℝ c, fun u hu => Pi.single_eq_of_ne
      (fun h : u = c => hu (h ▸ hc)) 1⟩
  exact Triangulation.convex_closedSimplex t (hmem v hv) (hmem w hw) (by norm_num) (by norm_num)
    (by norm_num)

/-- The middle of two different vertices has weight on both. -/
theorem edgeMiddle_apply_ne_zero {v w : Fin (exterior G).numVertices} (h : v ≠ w) :
    edgeMiddle v w v ≠ 0 ∧ edgeMiddle v w w ≠ 0 := by
  simp [edgeMiddle, h, Ne.symm h]

/-- The weighted sum of a function at the middle of two vertices. -/
theorem sum_edgeMiddle_mul (v w : Fin (exterior G).numVertices)
    (f : Fin (exterior G).numVertices → ℝ) :
    ∑ u, edgeMiddle v w u * f u = (f v + f w) / 2 := by
  simp [edgeMiddle, add_mul, sum_add_distrib, Pi.single_apply]
  ring

/-- **A pattern from the longitude.**  If a closed longitude crosses edges of the rim, its vertices
give a trivial loop of the exterior and the station cochain adds up to one along it, some acyclic
pattern has one point on each edge of the rim and none on the other boundary edges. -/
theorem exists_pattern_rim_of_longitude
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace (joinFaces n))
    (hR : R.IsRimOf G) (hknot : R.IsKnot) (c₀ : Fin n) {N : ℕ} (hN : 0 < N)
    {v w : ℕ → Fin (exterior G).numVertices} (hv : v N = v 0) (hw : w N = w 0)
    (hedge : ∀ i ≤ N, ({v i, w i} : Finset _) ∈ rimEdges G R ∧
      (vertexPair G (v i)).1.Nonempty ∧ (vertexPair G (w i)).1.Nonempty)
    (hface : ∀ i < N,
      ({v i, w i, v (i + 1), w (i + 1)} : Finset _) ∈ (exterior G).complex.faces)
    (hnull : ∀ h : ∀ i < N, segment ℝ (Pi.single (v i) (1 : ℝ)) (Pi.single (v (i + 1)) 1) ⊆
        (exterior G).geometricComplex.space,
      (polygonPath (q := fun i => Pi.single (v i) (1 : ℝ)) hN (by rw [hv])
        h).circleCurve.Nullhomotopic)
    (hstation : ∑ i ∈ range N, stationValue G c₀ (v i) (v (i + 1)) = 1) :
    ∃ P : (exterior G).tetraComplex.Pattern, P.IsAcyclic ∧
      (∀ x ∈ rimEdges G R, P.count x = 1) ∧
      ∀ x, (exterior G).tetraComplex.IsBoundaryEdge x → x ∉ rimEdges G R → P.count x = 0 := by
  classical
  have : Nonempty (Fin (exterior G).numVertices) := ⟨v 0⟩
  set X := (exterior G).geometricComplex.space
  have hX : IsPLManifoldSet 3 X := isPLManifoldSet_exterior G e
  have hXr : X = geometricRealization (exterior G).complex := (exterior G).space_geometricComplex
  -- the faces over the arcs, and the station angle there
  let B : Finset (Finset (Fin (exterior G).numVertices)) :=
    {t | t ∈ (exterior G).complex.faces ∧ ∀ a ∈ t, (vertexPair G a).1.Nonempty}
  have hB : ∀ t ∈ B, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t,
      stationValue G c₀ a c = stationValue G c₀ a b + stationValue G c₀ b c :=
    fun t ht a ha b hb c hc =>
      stationValue_add c₀ (mem_filter.1 ht).2.1 (mem_filter.1 ht).2.2 ha hb hc
  have hBne : ∀ t ∈ B, t.Nonempty := fun t ht =>
    ((exterior G).complex.isRelLowerSet_faces (mem_filter.1 ht).2.1).1
  have hBbd : ∀ t ∈ B, closedSimplex t ⊆ plBoundary 3 X := fun t ht x hx => by
    obtain ⟨-, hf, hne⟩ := mem_filter.1 ht
    refine (mem_plBoundary_exterior G e).2
      ⟨Set.mem_iUnion₂.2 ⟨t, hf, hx⟩, fun a ha => hne a ?_⟩
    exact by_contra fun h => ha (hx.2 a h)
  have hbdB : plBoundary 3 X ⊆ ⋃ t ∈ B, closedSimplex t := fun x hx => by
    obtain ⟨hx, hne⟩ := (mem_plBoundary_exterior G e).1 hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 hx
    let t : Finset (Fin (exterior G).numVertices) := {a ∈ s | x a ≠ 0}
    have ht : t.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hempty
      exact zero_ne_one ((Finset.sum_eq_zero fun a _ => by
        by_cases ha : a ∈ s
        · simpa using hempty ha
        · exact hxs.2 a ha).symm.trans hxs.1.2)
    refine Set.mem_iUnion₂.2 ⟨t, mem_filter.2 ⟨mem_univ _,
      ((exterior G).complex.isRelLowerSet_faces hs).2 (filter_subset _ _) ht,
      fun a ha => hne a (mem_filter.1 ha).2⟩, hxs.1, fun a ha => by_contra fun h => ha ?_⟩
    exact mem_filter.2 ⟨by_contra fun h' => h (hxs.2 a h'), h⟩
  let θ : (Fin (exterior G).numVertices → ℝ) → ℂ := fun x =>
    (cocycleAngle (stationValue G c₀) x : ℂ)
  have hθ : ContinuousOn θ (plBoundary 3 X) :=
    continuous_subtype_val.comp_continuousOn ((continuousOn_cocycleAngle hB hBne).mono hbdB)
  have hθ0 : ∀ x, θ x ≠ 0 := fun x => Circle.coe_ne_zero _
  obtain ⟨ω, hω⟩ := Triangulation.exists_isRootCocycle (T := exterior G) (θ := θ)
    (fun F hF => hθ.mono (Triangulation.closedSimplex_subset_plBoundary hX hF))
    fun F _ x _ => hθ0 x
  -- the part of the boundary off the other boundary edges
  let off : Finset (Finset (Fin (exterior G).numVertices)) :=
    {x | x.card = 2 ∧ (exterior G).tetraComplex.IsBoundaryEdge x ∧ x ∉ rimEdges G R}
  let V : Set (Fin (exterior G).numVertices → ℝ) := (⋃ x ∈ off, closedSimplex x)ᶜ
  have hV : IsOpen V :=
    (isClosed_biUnion_finset fun x _ => isClosed_closedSimplex x).isOpen_compl
  have hmid : ∀ (i : ℕ), i ≤ N → ∀ x : Fin (exterior G).numVertices → ℝ, x (v i) ≠ 0 → x (w i) ≠ 0 →
      x ∈ V := fun i hi x h₁ h₂ => by
    simp only [V, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro y hy hxy
    obtain ⟨-, hc, -, hn⟩ := mem_filter.1 hy
    refine hn ((eq_of_subset_of_card_le (s := ({v i, w i} : Finset _))
      (insert_subset (by_contra fun h => h₁ (hxy.2 _ h))
        (singleton_subset_iff.2 (by_contra fun h => h₂ (hxy.2 _ h)))) ?_) ▸ (hedge i hi).1)
    rw [hc]
    obtain ⟨a, b, hab, hne, -⟩ := mem_rimEdges.1 (hedge i hi).1
    rw [hab, card_pair hne]
  have hvw : ∀ i ≤ N, v i ≠ w i := fun i hi h => by
    obtain ⟨a, b, hab, hne, -⟩ := mem_rimEdges.1 (hedge i hi).1
    have := congrArg Finset.card hab
    simp [h, card_pair hne] at this
  -- the two polygons
  let quad : ℕ → Finset (Fin (exterior G).numVertices) := fun i => {v i, w i, v (i + 1), w (i + 1)}
  have hquad : ∀ i < N, quad i ∈ B := fun i hi => mem_filter.2 ⟨mem_univ _, hface i hi, by
    simp only [quad, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨(hedge i hi.le).2.1, (hedge i hi.le).2.2, (hedge (i + 1) hi).2.1,
      (hedge (i + 1) hi).2.2⟩⟩
  let m : ℕ → Fin (exterior G).numVertices → ℝ := fun i => edgeMiddle (v i) (w i)
  have hmq : ∀ i, m i ∈ closedSimplex (quad i) ∧ m (i + 1) ∈ closedSimplex (quad i) := fun i =>
    ⟨edgeMiddle_mem (by simp [quad]) (by simp [quad]),
      edgeMiddle_mem (by simp [quad]) (by simp [quad])⟩
  have hmclosed : m N = m 0 := by simp only [m, hv, hw]
  have hsegV : ∀ i < N, segment ℝ (m i) (m (i + 1)) ⊆ plBoundary 3 X ∩ V := by
    rintro i hi _ ⟨p, q, hp, hq, hpq, rfl⟩
    refine ⟨hBbd _ (hquad i hi)
      (Triangulation.convex_closedSimplex _ (hmq i).1 (hmq i).2 hp hq hpq), ?_⟩
    have h0 : ∀ j k, 0 ≤ m j k := fun j k => by
      have := ((hmq j).1).1.1 k
      exact this
    rcases hp.eq_or_lt with rfl | hp'
    · obtain rfl : q = 1 := by linarith
      simp only [zero_smul, one_smul, zero_add]
      obtain ⟨h₁, h₂⟩ := edgeMiddle_apply_ne_zero (hvw (i + 1) hi)
      exact hmid (i + 1) hi _ h₁ h₂
    · obtain ⟨h₁, h₂⟩ := edgeMiddle_apply_ne_zero (hvw i hi.le)
      have hpos : ∀ k, m i k ≠ 0 → (p • m i + q • m (i + 1)) k ≠ 0 := fun k hk => by
        have := mul_pos hp' ((h0 i k).lt_of_ne (Ne.symm hk))
        have := mul_nonneg hq (h0 (i + 1) k)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      exact hmid i hi.le _ (hpos _ h₁) (hpos _ h₂)
  let Pm := polygonPath (Z := plBoundary 3 X ∩ V) hN hmclosed hsegV
  let inX : C((plBoundary 3 X ∩ V : Set (Fin (exterior G).numVertices → ℝ)), X) :=
    ⟨fun z => ⟨z.1, z.2.1.1⟩, by fun_prop⟩
  let c : C(Circle, X) := inX.comp Pm.circleCurve
  have hsubX : ∀ i < N, closedSimplex (quad i) ⊆ X := fun i hi x hx =>
    hXr.symm.subset (Set.mem_iUnion₂.2 ⟨quad i, hface i hi, hx⟩)
  let δ : Fin (exterior G).numVertices → Fin (exterior G).numVertices → ℝ := fun a =>
    Pi.single a 1
  have hvq : ∀ i, δ (v i) ∈ closedSimplex (quad i) ∧ δ (v (i + 1)) ∈ closedSimplex (quad i) :=
    fun i =>
    ⟨⟨single_mem_stdSimplex ℝ _, fun u hu => Pi.single_eq_of_ne
      (fun h : u = v i => hu (by simp [quad, h])) 1⟩, single_mem_stdSimplex ℝ _, fun u hu =>
        Pi.single_eq_of_ne (fun h : u = v (i + 1) => hu (by simp [quad, h])) 1⟩
  have hsegm : ∀ i < N, segment ℝ (m i) (m (i + 1)) ⊆ X := fun i hi x hx => (hsegV i hi hx).1.1
  have hsegv : ∀ i < N, segment ℝ (Pi.single (v i) (1 : ℝ)) (Pi.single (v (i + 1)) 1) ⊆ X :=
    fun i hi => ((Triangulation.convex_closedSimplex _).segment_subset (hvq i).1 (hvq i).2).trans
      (hsubX i hi)
  have hc : c.Nullhomotopic := by
    have hcm : c = (polygonPath (Z := X) hN hmclosed hsegm).circleCurve := by
      ext1 z
      obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
      simp only [c, ContinuousMap.comp_apply, Path.circleCurve_exp]
      rfl
    obtain ⟨y, hy⟩ := hnull hsegv
    rw [hcm]
    exact ⟨y, (homotopic_polygonPath hN hmclosed (by rw [hv]) hsegm hsegv fun i hi =>
      ⟨closedSimplex (quad i), hsubX i hi, Triangulation.convex_closedSimplex _, (hmq i).1,
        (hmq i).2, (hvq i).1, (hvq i).2⟩).trans hy⟩
  -- the turning
  let fθ : C((plBoundary 3 X ∩ V : Set (Fin (exterior G).numVertices → ℝ)), Circle) :=
    ⟨fun z => cocycleAngle (stationValue G c₀) z.1, (((continuousOn_cocycleAngle hB hBne).mono
      hbdB).mono Set.inter_subset_left).domRestrict⟩
  have hdeg : circleDegreeHom fθ _ (FundamentalGroup.fromPath (.mk Pm)) =
      Multiplicative.ofAdd (1 : ℤ) := by
    refine circleDegreeHom_polygonPath hN hmclosed hsegV fθ (cocycleAngle (stationValue G c₀))
      (fun z => rfl) (fun i => (stationValue G c₀ (v i) (v (i + 1)) : ℝ) +
        ((stationValue G c₀ (v (i + 1)) (w (i + 1)) : ℝ) - stationValue G c₀ (v i) (w i)) / 2)
      (fun i hi r hr => ?_) ?_
    · have hva : v i ∈ quad i := by simp [quad]
      have hmem : (1 - r) • m i + r • m (i + 1) ∈ closedSimplex (quad i) :=
        Triangulation.convex_closedSimplex _ (hmq i).1 (hmq i).2 (by linarith [hr.2]) hr.1
          (by ring)
      rw [cocycleAngle_eq hB (hquad i hi) hmem hva, cocycleAngle_eq hB (hquad i hi) (hmq i).1 hva,
        ← Circle.exp_add]
      congr 1
      have hself : stationValue G c₀ (v i) (v i) = 0 := by
        have := hB _ (hquad i hi) _ hva _ hva _ hva
        omega
      have hw' := hB _ (hquad i hi) (v i) hva (v (i + 1)) (by simp [quad]) (w (i + 1))
        (by simp [quad])
      simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, sum_add_distrib,
        ← mul_sum, sum_edgeMiddle_mul, hself, hw']
      push_cast
      ring
    · rw [sum_add_distrib, ← Finset.sum_div,
        sum_range_sub fun i => (stationValue G c₀ (v i) (w i) : ℝ), hv, hw, sub_self, zero_div,
        add_zero]
      exact_mod_cast hstation
  obtain ⟨P, ⟨hP, hodd⟩, hsupp⟩ := exists_isOddSpanning_in (T := exterior G) hX hθ
    (fun x _ => hθ0 x) hω hV (c := c) (fun z => (Pm.circleCurve z).2) hc
    (τ := fθ.comp Pm.circleCurve) (fun z => by
      show θ _ = ((‖(cocycleAngle (stationValue G c₀) _ : ℂ)‖ : ℝ) : ℂ) * _
      rw [Circle.norm_coe, Complex.ofReal_one, one_mul]
      rfl)
    (not_nullhomotopic_line_comp Pm fθ hdeg)
  refine exists_rim_once (isPseudoManifold_exterior G e) (isCorridor_rimEdges e hR hknot) hP
    (fun x hx hxb => by_contra fun hxE => ?_) (μ := (exterior G).tetraComplex.capEdges ω)
    (fun x hx => ?_)
    hodd
  · obtain ⟨z, hz, hzV⟩ := hsupp x hx hxb
    exact hzV (Set.mem_iUnion₂.2 ⟨x.1, mem_filter.2 ⟨mem_univ _, P.card_fst hx, hxb, hxE⟩, hz⟩)
  · obtain ⟨F, hF, hF1⟩ := TetraComplex.exists_boundary_of_mem_capEdges hx
    exact ⟨F, hF, (mem_filter.1 hF).1, hF1⟩

/-- **A pattern on the standard rim.**  For a grid diagram of the trivial knot and a rim without
twist, some acyclic pattern of the exterior has one point on each edge of the rim and none on the
other boundary edges. -/
theorem exists_pattern_rim (hn : 3 ≤ n)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace (joinFaces n))
    (hR : R.IsRimOf G) (hknot : R.IsKnot) (h : G.Presents Knot.unknot.toSphere)
    (ht : twist G R = 0) :
    ∃ P : (exterior G).tetraComplex.Pattern, P.IsAcyclic ∧
      (∀ x ∈ rimEdges G R, P.count x = 1) ∧
      ∀ x, (exterior G).tetraComplex.IsBoundaryEdge x → x ∉ rimEdges G R → P.count x = 0 := by
  obtain ⟨N, hN, v, w, hv, hw, hedge, hface, hlink, hstat⟩ := exists_longitude hn hR hknot 0
  have hstep : ∀ i < N, ({v i, v (i + 1)} : Finset _) ∈ (exterior G).complex.faces := fun i hi =>
    ((exterior G).complex.isRelLowerSet_faces (hface i hi)).2 (by simp [subset_iff])
      (insert_nonempty _ _)
  exact exists_pattern_rim_of_longitude e hR hknot 0 hN hv hw hedge hface
    (fun _ => nullhomotopic_vertexPolygon hn h hN hv hstep (hlink.trans ht)) hstat

end LowDimensionalTopology.GridJoin
