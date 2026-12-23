/-
Fundamental cycles of a bordism with the same boundary differ by a boundary.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.SphereFundamentalCycle

/-!
# Uniqueness of fundamental cycles of bordisms

Two fundamental cycles of a bordism with the same boundary differ by a boundary: their
difference is a cycle which is zero in the homology relative to the collars, the collars
retract onto the ends, and the ends have no homology in the degree of the bordism.

## Main results

* `BordismB.exists_boundary_eq_of_halfLine_prod`: the cycles of degree `m + 1` of the product of
  the half line with a closed `m`-manifold are boundaries.
* `BordismB.exists_boundary_eq_of_mem_range_collar`: so are the cycles of degree `m + 1` carried
  by the image of an embedding of such a product.
* `BordismB.exists_boundary_eq_sub`: fundamental cycles of a bordism with the same boundary differ
  by a boundary.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {S S' : ClosedOrientedManifold m}

/-- The straight homotopy of the product `[0, ∞) × N` which collapses the half line to its end
point: at time `s` the point `(t, x)` goes to `(s t, x)`. -/
def halfLineCollapse (N : Type) [TopologicalSpace N] :
    C(unitInterval × (EuclideanHalfSpace 1 × N), EuclideanHalfSpace 1 × N) where
  toFun p := (Manifold.halfLineMk ((p.1 : ℝ) * Manifold.halfLineCoord p.2.1), p.2.2)
  continuous_toFun := by
    refine Continuous.prodMk (Manifold.continuous_halfLineMk.comp ?_) (by fun_prop)
    exact (continuous_subtype_val.comp continuous_fst).mul
      (Manifold.continuous_halfLineCoord.comp (continuous_fst.comp continuous_snd))

/-- At time `1` the collapse of the half line is the identity. -/
theorem homotopySlice_halfLineCollapse_one (N : Type) [TopologicalSpace N] :
    homotopySlice (halfLineCollapse N) 1 = ContinuousMap.id _ := by
  ext1 p
  change (Manifold.halfLineMk (((1 : unitInterval) : ℝ) * Manifold.halfLineCoord p.1), p.2) = p
  rw [Set.Icc.coe_one, one_mul, Manifold.halfLineMk_coord]

/-- At time `0` the collapse of the half line is the projection to the second factor, followed
by the inclusion of the second factor at the end point of the half line. -/
theorem homotopySlice_halfLineCollapse_zero (N : Type) [TopologicalSpace N] :
    homotopySlice (halfLineCollapse N) 0 =
      (⟨fun x => (Manifold.halfLineMk 0, x), by fun_prop⟩ :
        C(N, EuclideanHalfSpace 1 × N)).comp ContinuousMap.snd := by
  ext1 p
  change (Manifold.halfLineMk (((0 : unitInterval) : ℝ) * Manifold.halfLineCoord p.1), p.2) =
    (Manifold.halfLineMk 0, p.2)
  rw [Set.Icc.coe_zero, zero_mul]

/-- **The product of the half line with a closed `m`-manifold has no cycles of degree `m + 1`
up to boundaries**: the product retracts onto the manifold, which has no homology above its
dimension. -/
theorem exists_boundary_eq_of_halfLine_prod (N : ClosedOrientedManifold m)
    {c : singularChain (EuclideanHalfSpace 1 × N.carrier) (m + 1)}
    (hc : singularChainBoundary (EuclideanHalfSpace 1 × N.carrier) (m + 1) c = 0) :
    ∃ b : singularChain (EuclideanHalfSpace 1 × N.carrier) (m + 2),
      singularChainBoundary (EuclideanHalfSpace 1 × N.carrier) (m + 2) b = c := by
  set ι : C(N.carrier, EuclideanHalfSpace 1 × N.carrier) :=
    ⟨fun x => (Manifold.halfLineMk 0, x), by fun_prop⟩
  -- the map of chains induced by the identity is the identity
  have hid : singularChainPush (m + 1) (ContinuousMap.id (EuclideanHalfSpace 1 × N.carrier)) c =
      c := by
    have h : singularSimplexMap (m + 1) (ContinuousMap.id (EuclideanHalfSpace 1 × N.carrier)) =
        id := funext fun σ => SingularSimplex.ext_toMap fun _ => rfl
    simp only [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]
  -- the prism identity for the collapse: `c` is homologous to its projection to the end
  have hP := singularChainBoundary_prismOperator_succ (halfLineCollapse N.carrier) m c
  rw [hc, map_zero, sub_zero, homotopySlice_halfLineCollapse_one, hid,
    homotopySlice_halfLineCollapse_zero, singularChainPush_comp] at hP
  have hcyc : singularChainBoundary N.carrier (m + 1)
      (singularChainPush (m + 1) ContinuousMap.snd c) = 0 := by
    rw [singularChainBoundary_singularChainPush, hc, map_zero]
  obtain ⟨b₀, hb₀⟩ := Manifold.exists_boundary_eq_of_finrank_lt (I := 𝓡 m) (M := N.carrier)
    (i := m + 1) (by simp) hcyc
  refine ⟨prismOperator (halfLineCollapse N.carrier) (m + 1) c + singularChainPush (m + 2) ι b₀, ?_⟩
  have hpush := singularChainBoundary_singularChainPush (m + 2) ι b₀
  rw [map_add, hP, hpush]
  change c - singularChainPush (m + 1) ι (singularChainPush (m + 1) ContinuousMap.snd c) +
    singularChainPush (m + 1) ι (singularChainBoundary N.carrier (m + 2) b₀) = c
  rw [hb₀]
  abel

/-- **A cycle of degree `m + 1` carried by the image of an embedding of the product of the half
line with a closed `m`-manifold is a boundary.** -/
theorem exists_boundary_eq_of_mem_range_collar (N : ClosedOrientedManifold m) {Y : Type}
    [TopologicalSpace Y] (f : C(EuclideanHalfSpace 1 × N.carrier, Y))
    (hf : Topology.IsEmbedding f) {u : singularChain Y (m + 1)}
    (hu : u ∈ singularChainsIn Y (Set.range f) (m + 1))
    (hcyc : singularChainBoundary Y (m + 1) u = 0) :
    ∃ b : singularChain Y (m + 2), singularChainBoundary Y (m + 2) b = u := by
  obtain ⟨c, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding hf hu
  have hc : singularChainBoundary (EuclideanHalfSpace 1 × N.carrier) (m + 1) c = 0 := by
    refine singularChainPush_injective m hf.injective ?_
    have h := singularChainBoundary_singularChainPush (m + 1) f c
    rw [hcyc] at h
    rw [map_zero]
    exact h.symm
  obtain ⟨b, hb⟩ := exists_boundary_eq_of_halfLine_prod N hc
  refine ⟨singularChainPush (m + 2) f b, ?_⟩
  have h := singularChainBoundary_singularChainPush (m + 2) f b
  rw [h]
  change singularChainPush (m + 1) f (singularChainBoundary _ (m + 2) b) = _
  rw [hb]

/-- **Fundamental cycles of a bordism with the same boundary differ by a boundary.** -/
theorem exists_boundary_eq_sub (W : BordismB S S') {w w' : singularChain W.carrier (m + 1)}
    (hw : Manifold.IsFundamentalCycle W.orientation w)
    (hw' : Manifold.IsFundamentalCycle W.orientation w')
    (h : singularChainBoundary W.carrier (m + 1) w = singularChainBoundary W.carrier (m + 1) w') :
    ∃ b : singularChain W.carrier (m + 2), singularChainBoundary W.carrier (m + 2) b = w' - w := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := hw.1
  -- the two open collars of width one
  set A : Set W.carrier := W.inCollar '' {p | Manifold.halfLineCoord p.1 < 1}
  set B : Set W.carrier := W.outCollar '' {p | Manifold.halfLineCoord p.1 < 1}
  have hAo : IsOpen A := W.isOpenEmbedding_inCollar.isOpenMap _
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hBo : IsOpen B := W.isOpenEmbedding_outCollar.isOpenMap _
    (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hAB : Disjoint A B :=
    W.disjoint_range.mono (Set.image_subset_range _ _) (Set.image_subset_range _ _)
  -- their complement is a compact set of interior points
  have hK : IsCompact (A ∪ B)ᶜ := (hAo.union hBo).isClosed_compl.isCompact
  have hKi : ∀ x ∈ (A ∪ B)ᶜ, (𝓡∂ (m + 1)).IsInteriorPoint x := by
    intro x hx
    by_contra hxb
    have hxb' : x ∈ (𝓡∂ (m + 1)).boundary W.carrier :=
      (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_left hxb
    rw [W.boundary_eq] at hxb'
    rcases hxb' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact hx (Or.inl ⟨p, (show p.1.1 0 = 0 from hp).trans_lt one_pos, rfl⟩)
    · exact hx (Or.inr ⟨p, (show p.1.1 0 = 0 from hp).trans_lt one_pos, rfl⟩)
  -- the difference is zero at the points of the complement, hence relative to the collars
  have hloc : ∀ x ∈ (A ∪ B)ᶜ, HomologousRel {x}ᶜ (w' - w) 0 := fun x hx => by
    obtain ⟨e, u, hu, he⟩ := Manifold.IsLocalCycleAt.homologousRel hn (hKi x hx)
      (show Manifold.IsLocalCycleAt W.orientation w x from hw.2.2 x (hKi x hx))
      (show Manifold.IsLocalCycleAt W.orientation w' x from hw'.2.2 x (hKi x hx))
    exact ⟨-e, -u, Submodule.neg_mem _ hu, by rw [map_neg, he]; abel⟩
  have hb : singularChainBoundary W.carrier (m + 1) (w' - w) ∈
      singularChainsIn W.carrier ((A ∪ B)ᶜ)ᶜ (m + 1 - 1) := by
    rw [map_sub, h, sub_self]
    exact Submodule.zero_mem _
  obtain ⟨e, u, hu, he⟩ := (Manifold.isLocallyDetected_of_isInteriorPoint (I := 𝓡∂ (m + 1)) hn hK
    hKi).2 (w' - w) hb hloc
  rw [compl_compl] at hu
  -- the part carried by the collars splits into two cycles
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ :=
    exists_add_of_mem_singularChainsIn_union_of_disjoint hAo hBo hAB hu
  have hsum : singularChainBoundary W.carrier (m + 1) u₁ +
      singularChainBoundary W.carrier (m + 1) u₂ = 0 := by
    have h2 := congrArg (singularChainBoundary W.carrier (m + 1)) he
    rw [singularChainBoundary_singularChainBoundary, map_sub, map_sub, map_zero, map_sub, h,
      sub_self, sub_zero, zero_sub, map_add] at h2
    rw [← neg_eq_zero]
    exact h2.symm
  have h₁ : singularChainBoundary W.carrier (m + 1) u₁ = 0 := by
    refine eq_zero_of_mem_singularChainsIn_of_disjoint hAB
      (singularChainBoundary_mem_singularChainsIn hu₁) ?_
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact Submodule.neg_mem _ (singularChainBoundary_mem_singularChainsIn hu₂)
  have h₂ : singularChainBoundary W.carrier (m + 1) u₂ = 0 := by
    rw [h₁, zero_add] at hsum
    exact hsum
  -- each of them is a boundary, the collars retracting onto the ends
  obtain ⟨b₁, hb₁⟩ := exists_boundary_eq_of_mem_range_collar S
    ⟨W.inCollar, W.continuous_inCollar⟩ W.isOpenEmbedding_inCollar.isEmbedding
    (singularChainsIn_mono (Set.image_subset_range _ _) _ hu₁) h₁
  obtain ⟨b₂, hb₂⟩ := exists_boundary_eq_of_mem_range_collar S'
    ⟨W.outCollar, W.continuous_outCollar⟩ W.isOpenEmbedding_outCollar.isEmbedding
    (singularChainsIn_mono (Set.image_subset_range _ _) _ hu₂) h₂
  refine ⟨-e - b₁ - b₂, ?_⟩
  rw [map_sub, map_sub, map_neg, he, hb₁, hb₂]
  change (-(0 - (w' - w) - (u₁ + u₂)) - u₁ - u₂ : singularChain W.carrier (m + 1)) = w' - w
  abel

end BordismB
