import Canon.AlgebraicTopology.TQFT.TCFT.ModuliSpace
import Canon.Lemmas.ComplementaryLemmas.BorderedDisc.ArcGluing
import Canon.Lemmas.ComplementaryLemmas.BorderedDisc.Pieces

/-!
# The types of stable surfaces

A surface with nodes whose components are all stable is of a stable type: the sum over the
components of what they have more than they need is what the whole surface has more than it needs.

## Main results

* `ComplementaryLemmas.BorderedDisc.isStableType_of_isStable`: the type of a stable surface is stable.
* `ComplementaryLemmas.BorderedDisc.eq_of_isStable_three`: a stable surface of genus zero with one hole and
  three marked boundary points is a sphere with one hole, without nodes.
-/

open Set Filter Metric Topology Module Bruschlinsky

noncomputable section

namespace ComplementaryLemmas.BorderedDisc

section Coordinates

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ} (c : BoundaryCoordinates X n)

/-- The inverse of a point of the circle lies in the domain of each boundary coordinate. -/
theorem inv_mem_target (i : Fin n) (ζ : Circle) : (ζ : ℂ)⁻¹ ∈ (c.coord i).target :=
  c.closedBall_subset i (mem_closedBall_zero_iff.2 (by rw [norm_inv, Circle.norm_coe, inv_one]))

/-- Different points of the boundary circles are different points of the surface. -/
theorem eq_of_boundaryParam_eq {i j : Fin n} {ζ ξ : Circle}
    (h : c.boundaryParam i ζ = c.boundaryParam j ξ) : i = j ∧ ζ = ξ := by
  have hb (ζ : Circle) : (ζ : ℂ)⁻¹ ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (by rw [norm_inv, Circle.norm_coe, inv_one])
  rcases eq_or_ne i j with rfl | hij
  · have := (c.coord i).symm.injOn (inv_mem_target c i ζ) (inv_mem_target c i ξ) h
    exact ⟨rfl, Circle.ext (inv_injective this)⟩
  · exact (Set.disjoint_left.1 (c.pairwise_disjoint hij) ⟨_, hb ζ, h⟩ ⟨_, hb ξ, rfl⟩).elim

/-- The boundary circles are parametrised continuously. -/
theorem continuous_boundaryParam (i : Fin n) : Continuous (c.boundaryParam i) :=
  (c.coord i).continuousOn_symm.comp_continuous
    (continuous_subtype_val.inv₀ fun ζ => Circle.coe_ne_zero ζ) (inv_mem_target c i)

/-- The boundary circles belong to the surface with holes. -/
theorem boundaryParam_mem_surface (i : Fin n) (ζ : Circle) : c.boundaryParam i ζ ∈ c.surface := by
  rintro j ⟨w, hw, h⟩
  have hb : (ζ : ℂ)⁻¹ ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (by rw [norm_inv, Circle.norm_coe, inv_one])
  rcases eq_or_ne j i with rfl | hij
  · have := (c.coord j).symm.injOn (c.closedBall_subset j (ball_subset_closedBall hw))
      (inv_mem_target c j ζ) h
    rw [this, mem_ball_zero_iff, norm_inv, Circle.norm_coe, inv_one] at hw
    exact lt_irrefl _ hw
  · exact Set.disjoint_left.1 (c.pairwise_disjoint hij) ⟨w, ball_subset_closedBall hw, h⟩
      ⟨_, hb, rfl⟩

/-- The surface with holes is closed. -/
theorem isClosed_surface : IsClosed c.surface := by
  have : c.surface = (⋃ i, (c.coord i).symm '' ball 0 1)ᶜ := by
    ext x
    simp [BoundaryCoordinates.surface]
  rw [this]
  exact (isOpen_iUnion fun i => (c.coord i).isOpen_image_symm_of_subset_target isOpen_ball
    (ball_subset_closedBall.trans (c.closedBall_subset i))).isClosed_compl

/-- The points of the boundary circles are not planar. -/
theorem not_isPlanarAt_boundary (i : Fin n) (ζ : Circle) :
    ¬ Surface.IsPlanarAt (⟨_, boundaryParam_mem_surface c i ζ⟩ : c.surface) := by
  refine Surface.not_isPlanarAt_of_mem_closure_compl _
    (FloerAnalysis.Stab.isPlanarAt_of_chartedSpace _) ?_
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  refine closure_mono ?_ (((c.coord i).continuousOn_symm.mono
    (hcl ▸ c.closedBall_subset i)).image_closure ⟨(ζ : ℂ)⁻¹, ?_, rfl⟩)
  · exact fun x hx hs => hs i hx
  · rw [hcl, mem_closedBall_zero_iff, norm_inv, Circle.norm_coe, inv_one]

end Coordinates

/-- A point of the circle does not lie on the short arcs about another point. -/
theorem eventually_exp_ne {ζ ξ : Circle} (h : ζ ≠ ξ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, |t| ≤ 2 * ε → ζ * Circle.exp t ≠ ξ := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ζ * Circle.exp t ≠ ξ :=
    (by fun_prop : Continuous fun t : ℝ => ζ * Circle.exp t).continuousAt.eventually_ne (by simpa)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with ε hε t ht
  exact h2 (by rw [Real.dist_0_eq_abs]; linarith [hε.2])

variable {g h r s : ℕ} (S : MarkedBorderedSurface g h r s)

/-- The branches of the nodes. -/
def branch : Fin S.nodes ⊕ Fin S.nodes → Fin S.holes × Circle :=
  Sum.elim (fun j => (S.node j).1) fun j => (S.node j).2

/-- The branches of the nodes are different. -/
theorem branch_injective : Function.Injective (branch S) := by
  have h : branch S = nodalSpecialPoints S.boundaryMark S.node ∘
      Sum.elim (fun j => .inr (j, false)) (fun j => .inr (j, true)) := by
    ext1 (j | j) <;> rfl
  rw [h]
  refine S.injective_special.comp ?_
  rintro (i | i) (j | j) hij <;> simp_all

/-- The angle `t` in the direction of the boundary at the first branch of a node, and in the
opposite direction at the second. -/
def angle {J : Type*} (j : J ⊕ J) (t : ℝ) : ℝ := Sum.elim (fun _ => t) (fun _ => -t) j

/-- The angle has the size of `t`. -/
theorem abs_angle {J : Type*} (j : J ⊕ J) (t : ℝ) : |angle j t| = |t| := by
  rcases j with j | j <;> simp [angle]

/-- The arc of half-width `ε` about a branch of a node, in the direction of the boundary at the
first branch and in the opposite direction at the second. -/
def arc (ε : ℝ) (j : Fin S.nodes ⊕ Fin S.nodes) : C(Icc (-ε) ε, S.coords.surface) :=
  ⟨fun t => ⟨S.coords.boundaryParam (branch S j).1
    ((branch S j).2 * Circle.exp (angle j t)), boundaryParam_mem_surface _ _ _⟩, by
    refine Continuous.subtype_mk ((continuous_boundaryParam _ _).comp ?_) _
    rcases j with j | j <;> simp only [angle, Sum.elim_inl, Sum.elim_inr] <;> fun_prop⟩

/-- Short arcs about the branches of the nodes are disjoint. -/
theorem eventually_arc_injective : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    Function.Injective fun p : (Fin S.nodes ⊕ Fin S.nodes) × Icc (-ε) ε => arc S ε p.1 p.2 := by
  have h (j k : Fin S.nodes ⊕ Fin S.nodes) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), j ≠ k →
      (branch S j).1 = (branch S k).1 →
      ∀ t, |t| ≤ 2 * ε → (branch S j).2 * Circle.exp t ≠ (branch S k).2 := by
    by_cases hjk : j ≠ k ∧ (branch S j).1 = (branch S k).1
    · filter_upwards [eventually_exp_ne fun h2 => hjk.1 (branch_injective S (Prod.ext hjk.2 h2))]
        with ε hε _ _ using hε
    · exact .of_forall fun ε h1 h2 => (hjk ⟨h1, h2⟩).elim
  filter_upwards [eventually_all.2 fun j => eventually_all.2 (h j),
    Ioo_mem_nhdsGT one_pos] with ε hε h1
  rintro ⟨j, t⟩ ⟨k, u⟩ he
  obtain ⟨e1, e2⟩ := eq_of_boundaryParam_eq S.coords (congrArg Subtype.val he)
  have ht := abs_angle j t ▸ abs_le.2 t.2
  have hu := abs_angle k u ▸ abs_le.2 u.2
  by_cases hjk : j = k
  · subst hjk
    have e3 : angle j t = angle j u := Circle.exp_injOn_Icc (a := -1) (b := 1)
      (by linarith [Real.pi_gt_three]) (abs_le.1 (ht.trans h1.2.le)) (abs_le.1 (hu.trans h1.2.le))
      (mul_left_cancel e2)
    refine Prod.ext rfl (Subtype.ext ?_)
    rcases j with j | j
    exacts [e3, neg_injective e3]
  · refine (hε j k hjk e1 (angle j t - angle k u) ?_ ?_).elim
    · exact (abs_sub _ _).trans (by linarith)
    · rw [Circle.exp_sub, ← mul_div_assoc, e2, mul_div_cancel_right]

/-- The smoothing glues the two arcs about each node. -/
theorem smoothingRel_iff {ε : ℝ} {x y : S.coords.surface} :
    S.coords.SmoothingRel S.node ε x y ↔
      ∃ j t, x = arc S ε (.inl j) t ∧ y = arc S ε (.inr j) t := by
  constructor
  · rintro ⟨j, t, ht, hx, hy⟩
    exact ⟨j, ⟨t, abs_le.1 ht⟩, Subtype.ext hx, Subtype.ext hy⟩
  · rintro ⟨j, t, rfl, rfl⟩
    exact ⟨j, t, abs_le.2 t.2, rfl, rfl⟩

/-- If the smoothing has no boundary, then there are no holes. -/
theorem holes_eq_zero (S : MarkedBorderedSurface g 0 r s) : S.holes = 0 := by
  by_contra hne
  have i₀ : Fin S.holes := ⟨0, Nat.pos_of_ne_zero hne⟩
  have : Nontrivial Circle := ⟨_, _, Circle.exp_pi_ne_one⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  obtain ⟨ζ₀, hζ₀⟩ := (finite_range fun j => (branch S j).2).exists_notMem
  have h (j) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, |t| ≤ 2 * ε → (branch S j).2 * Circle.exp t ≠ ζ₀ :=
    eventually_exp_ne fun h => hζ₀ ⟨j, h⟩
  obtain ⟨ε, ⟨B, -, hB, ⟨e⟩⟩, hε, h0⟩ :=
    (S.smoothing.and ((eventually_all.2 h).and self_mem_nhdsWithin)).exists
  let U : Set S.coords.surface := (⋃ j, range (arc S ε j))ᶜ
  have hU : IsOpen U := (isClosed_iUnion_of_finite fun j =>
    (isCompact_range (arc S ε j).continuous).isClosed).isOpen_compl
  have hmem (j t) : arc S ε j t ∉ U := fun h => h (mem_iUnion.2 ⟨j, mem_range_self t⟩)
  let x : U := ⟨⟨_, boundaryParam_mem_surface S.coords i₀ ζ₀⟩, by
    rintro ⟨_, ⟨j, rfl⟩, t, ht⟩
    have := (eq_of_boundaryParam_eq S.coords (congrArg Subtype.val ht)).2
    refine hε j _ ?_ this
    rw [abs_angle]
    linarith [abs_le.2 t.2]⟩
  have hx := ArcGluing.isOpenEmbedding_mk (fun x y => (smoothingRel_iff S).1) hU
    (fun j => hmem (.inl j)) fun j => hmem (.inr j)
  refine not_isPlanarAt_boundary S.coords i₀ ζ₀ ((Surface.isPlanarAt_subtype_iff hU (x := x)).2
    ((Surface.isPlanarAt_iff_of_isOpenEmbedding hx).1
      ((Surface.isPlanarAt_homeomorph_iff e).1 ?_)))
  by_contra hp
  obtain ⟨i, -⟩ := mem_iUnion.1 ((FurtherTheory.SurfaceGenus.not_isPlanarAt_iff B _).1 hp)
  exact (hB ▸ i).elim0

/-- The surface is not empty. -/
theorem nonempty_components : Nonempty (ConnectedComponents S.carrier) := by
  obtain ⟨ε, B, -, -, ⟨e⟩⟩ := S.smoothing.exists
  obtain ⟨x⟩ := nonempty_carrier B
  obtain ⟨y, -⟩ := Quot.exists_rep (e.symm x)
  exact ⟨ConnectedComponents.mk y.1⟩

/-- **The rank of the smoothing.** The sum of `2 g_v + h_v - 1`, or `2 g_v` without holes, over the
components, and the number of nodes, are bounded by the type and the number of components. -/
theorem sum_add_nodes_le [Fintype (ConnectedComponents S.carrier)] :
    ∑ v : ConnectedComponents S.carrier,
      (2 * Surface.genus {x : S.carrier // ConnectedComponents.mk x = v} +
        (Nat.card {i // ConnectedComponents.mk (S.coords.point i) = v} - 1)) + S.nodes + 1 ≤
      2 * g + (h - 1) + Fintype.card (ConnectedComponents S.carrier) := by
  obtain ⟨ε, ⟨B, hg, hh, ⟨e⟩⟩, hε, h0⟩ :=
    (S.smoothing.and ((eventually_arc_injective S).and self_mem_nhdsWithin)).exists
  have := S.compactSpace
  have : CompactSpace S.coords.surface :=
    isCompact_iff_compactSpace.1 (isClosed_surface S.coords).isCompact
  have : ContractibleSpace (Icc (-ε) ε) :=
    (convex_Icc _ _).contractibleSpace (nonempty_Icc.2 (by linarith))
  have := nonempty_components S
  have key := ArcGluing.add_card_le_rank (a := arc S ε ∘ .inl) (b := arc S ε ∘ .inr)
    (r := S.coords.SmoothingRel S.node ε) (by rwa [Sum.elim_comp_inl_inr])
    (fun x y => smoothingRel_iff S) (fun x => ConnectedComponents.mk (x : S.carrier))
    (fun m hm => exists_eq_comp_component S.coords hm) (le_rank_surface S.coords)
    ((pullbackEquiv e).rank_eq.symm.le.trans (rank_carrier_le B))
  rwa [Fintype.card_fin, hg, hh] at key

/-- The sizes of the fibres of a map add up to the size of its source. -/
theorem sum_card_fiber {ι V : Type*} [Fintype ι] [Fintype V] (f : ι → V) :
    ∑ v, Nat.card {i // f i = v} = Fintype.card ι := by
  classical
  simp_rw [Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv f)]

variable {S}

/-- **Counting.** In a stable surface the number of components, the sum of their genera, the number
of holes and the number of nodes are bounded by the type. -/
theorem counts [Fintype (ConnectedComponents S.carrier)] (hS : S.IsStable) :
    let c := Fintype.card (ConnectedComponents S.carrier)
    let G := ∑ v : ConnectedComponents S.carrier,
      Surface.genus {x : S.carrier // ConnectedComponents.mk x = v}
    0 < c ∧ 5 * c ≤ 4 * G + 2 * S.holes + (r + 2 * S.nodes) + 2 * s ∧
      2 * G + S.nodes + 1 ≤ 2 * g + (h - 1) + c ∧
      2 * G + S.holes + S.nodes + 1 ≤ 2 * g + (h - 1) + 2 * c := by
  let G (v : ConnectedComponents S.carrier) : ℕ :=
    Surface.genus {x : S.carrier // ConnectedComponents.mk x = v}
  let H (v : ConnectedComponents S.carrier) : ℕ :=
    Nat.card {i // ConnectedComponents.mk (S.coords.point i) = v}
  let P (v : ConnectedComponents S.carrier) : ℕ :=
    Nat.card {p // ConnectedComponents.mk
      (S.coords.point (nodalSpecialPoints S.boundaryMark S.node p).1) = v}
  let Q (v : ConnectedComponents S.carrier) : ℕ :=
    Nat.card {j // ConnectedComponents.mk (S.interiorMark j) = v}
  have hstab (v) : 5 ≤ 4 * G v + 2 * H v + P v + 2 * Q v := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe v
    have e : connectedComponent x = {y | ConnectedComponents.mk y = ConnectedComponents.mk x} :=
      Set.ext fun y => ConnectedComponents.coe_eq_coe'.symm
    have := hS x
    rw [e] at this
    exact this
  have h1 : ∑ v, (2 * G v + (H v - 1)) + S.nodes + 1 ≤
      2 * g + (h - 1) + Fintype.card (ConnectedComponents S.carrier) := sum_add_nodes_le S
  have h2 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hstab v
  have h3 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    (by omega : 2 * G v + H v ≤ 2 * G v + (H v - 1) + 1)
  have h4 : ∑ v, H v = S.holes := (sum_card_fiber _).trans (Fintype.card_fin _)
  have h5 : ∑ v, P v = r + 2 * S.nodes := (sum_card_fiber _).trans (by simp [mul_comm])
  have h6 : ∑ v, Q v = s := (sum_card_fiber _).trans (Fintype.card_fin _)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, h4, h5, h6] at h1 h2 h3
  have h7 : ∑ v : ConnectedComponents S.carrier,
    Surface.genus {x : S.carrier // ConnectedComponents.mk x = v} = ∑ v, G v := rfl
  exact ⟨Fintype.card_pos_iff.2 (nonempty_components S), by omega, by omega, by omega⟩

/-- **The type of a stable surface is stable.** -/
theorem isStableType_of_isStable (hS : S.IsStable) :
    MarkedBorderedSurface.IsStableType g h r s := by
  have := S.compactSpace
  have := StableMappingClass.Moduli.finite_connectedComponents S.carrier
  have := Fintype.ofFinite (ConnectedComponents S.carrier)
  obtain ⟨h1, h2, h3, h4⟩ := counts hS
  rw [MarkedBorderedSurface.IsStableType]
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have := holes_eq_zero S
    omega
  · omega

/-- There are no stable surfaces of a type that is not stable. -/
theorem isEmpty_moduli (hn : ¬ MarkedBorderedSurface.IsStableType g h r s) :
    IsEmpty (MarkedBorderedSurface.Moduli g h r s) :=
  ⟨Quot.ind fun S => hn (isStableType_of_isStable S.2)⟩

/-- A stable surface of genus zero with one hole, three marked boundary points and no other marked
points has no nodes; it is a sphere with one hole. -/
theorem eq_of_isStable_three {S : MarkedBorderedSurface 0 1 3 0} (hS : S.IsStable) :
    S.nodes = 0 ∧ S.holes = 1 ∧ Surface.IsOfType S.carrier 0 0 0 := by
  have := S.compactSpace
  have := StableMappingClass.Moduli.finite_connectedComponents S.carrier
  have := Fintype.ofFinite (ConnectedComponents S.carrier)
  obtain ⟨h1, h2, h3, h4⟩ := counts hS
  obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.1
    (by omega : Fintype.card (ConnectedComponents S.carrier) = 1)
  have h5 : Surface.genus {x : S.carrier // ConnectedComponents.mk x = v} = 0 :=
    Finset.sum_eq_zero_iff.1 (by omega : ∑ v : ConnectedComponents S.carrier,
      Surface.genus {x : S.carrier // ConnectedComponents.mk x = v} = 0) v (Finset.mem_univ v)
  obtain ⟨g, hg, -⟩ := StableMappingClass.Moduli.exists_types_of_components S.carrier
  have h6 := hg v
  rw [← StableMappingClass.Moduli.PolygonModel.genus_eq_of_isOfType h6, h5] at h6
  refine ⟨by omega, by omega, h6.of_homeomorph
    ((Homeomorph.setCongr (eq_univ_of_forall fun x => hv _)).trans (Homeomorph.Set.univ _))⟩

end ComplementaryLemmas.BorderedDisc
