/-
Signs of cones over maps of links of vertices.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.VertexBase
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.VertexCones

/-!
# Signs of cones over maps of links

The base of the block of a vertex is a copy of the link of the vertex in a derived subdivision, so
bijections of links give bijections of blocks, linear on the radii.  One fixed on a top face of
the link keeps the orientation, and one that is a reflection of the sphere in a chart reverses
it.

## Main results

* `HandleCalculus.exists_linkCone`: fixed on a top face.
* `HandleCalculus.exists_reflectionCone`: reflections.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {m : ℕ} {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E}
  {hc : IsCentreMap K c} {v : E} {i : E → E} {q : E → Fin (m + 1) → ℝ}

variable (hK : K.faces.Finite) (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2) (ω : K.Orientation (m + 1))
  (hv : ({v} : Finset E) ∈ K.faces) (hc₁ : IsCentreMap (derived K c hc) c₁)
  (hq : IsPiecewiseAffineBijOn q ((derived K c hc).link {v}).space (Metric.sphere 0 1))
  (hi : IsPiecewiseAffineBijOn i ((derived K c hc).link {v}).space
    (upperLink (derived K c hc) c₁ hc₁ {v}).space)
  (hiinv : InvOn i (eraseMap {v} hc₁) (upperLink (derived K c hc) c₁ hc₁ {v}).space
    ((derived K c hc).link {v}).space)

include hv in
omit hc₁ [FiniteDimensional ℝ E] in
/-- The vertex of a derived subdivision. -/
theorem singleton_mem_derived_of_vertex : ({v} : Finset E) ∈ (derived K c hc).faces :=
  singleton_mem_derived.2 ⟨{v}, hv, hc.apply_singleton hv⟩

include hK hKc hv hq hi hiinv

/-- **Fixed on a top face.**  A self-bijection of the link fixed on a top face gives a bijection
of the block that keeps the orientation. -/
theorem exists_linkCone {g : E → E}
    (hg : IsPiecewiseAffineBijOn g ((derived K c hc).link {v}).space
      ((derived K c hc).link {v}).space)
    (hTc : ∀ s ∈ (derived K c hc).faces, s.card ≤ m + 2) {u : Finset E}
    (hu : u ∈ (derived K c hc).faces) (hvu : v ∈ u) (huc : u.card = m + 2)
    (hfix : EqOn g id (convexHull ℝ ((u.erase v : Finset E) : Set E))) :
    ∃ G : E → E, IsPiecewiseAffineBijOn G (dualCell (derived K c hc) c₁ {v})
        (dualCell (derived K c hc) c₁ {v}) ∧
      (∀ y ∈ (upperLink (derived K c hc) c₁ hc₁ {v}).space, ∀ t ∈ Icc (0 : ℝ) 1,
        G (v + t • (y - v)) = v + t • (i (g (eraseMap {v} hc₁ y)) - v)) ∧
      HasSign ω ω G (dualCell (derived K c hc) c₁ {v}) 1 := by
  have hvD := singleton_mem_derived_of_vertex hv (hc := hc)
  have hE := isPiecewiseAffineBijOn_eraseMap_link hK hv hc₁
  obtain ⟨P₀, -, hP₀, hP₀s, hconn, -, hne, -⟩ :=
    exists_chart_vertexCone (finite_derived hK) hvD (hq.comp hE)
  obtain ⟨G, hG, -, hval⟩ :=
    exists_vertexCone (finite_derived hK) hvD hvD hne (hi.comp (hg.comp hE))
  refine ⟨G, hG, hval, hP₀s ▸ hasSign_one_of_fixed_topFace hK hKc ω (finite_derived hK) hTc hc₁
    hP₀ hP₀s hconn (hP₀s ▸ (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.le)
    (hP₀s.symm ▸ hG) hu hvu huc fun x hx ↦ ?_⟩
  have hS : ({v} : Finset E) ∈ {r : Finset E | v ∈ r ∧ r ⊆ u} :=
    ⟨Finset.mem_singleton_self v, Finset.singleton_subset_iff.2 hvu⟩
  have hune : u ∈ {r : Finset E | v ∈ r ∧ r ⊆ u} \ {({v} : Finset E)} :=
    ⟨⟨hvu, subset_rfl⟩, fun h ↦ by
      rw [mem_singleton_iff] at h
      rw [h, Finset.card_singleton] at huc
      omega⟩
  rw [chainSet_eq_coneOver hvD hS (fun r hr ↦ Finset.singleton_subset_iff.2 hr.1)
    ⟨c₁ u, mem_iUnion₂.2 ⟨{u}, ⟨⟨by simp [hu], by simp⟩, by simpa using hune⟩, by simp⟩⟩,
    hc₁.apply_singleton hvD] at hx
  obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hx
  have hyb : y ∈ (upperLink (derived K c hc) c₁ hc₁ {v}).space := by
    rw [space_upperLink hc₁]
    exact chainSet_mono (fun r hr ↦ (Finset.singleton_subset_iff.2 hr.1.1).ssubset_of_ne
      (Ne.symm hr.2)) hy
  obtain ⟨C, l, hC, hCS, hl, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hy
  have hmem : eraseMap {v} hc₁ (∑ r ∈ C, l r • c₁ r) ∈
      convexHull ℝ ((u.erase v : Finset E) : Set E) := by
    rw [eraseMap_sum_smul hv hc₁ hC (fun r _ ↦ hl r) hl1]
    refine (convex_convexHull ℝ _).sum_mem (fun r _ ↦ hl r) hl1 fun r hr ↦ ?_
    refine convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset_erase v (hCS hr).1.2))
      (openFace_subset_convexHull _ (hc₁ _ ((derived K c hc).down_closed (hC.1 r hr)
        (Finset.erase_subset v r) ?_)))
    rw [Finset.erase_nonempty (hCS hr).1.1]
    exact Finset.one_lt_card_iff_nontrivial.1 <| by
      simpa using Finset.card_lt_card ((Finset.singleton_subset_iff.2 (hCS hr).1.1).ssubset_of_ne
        (Ne.symm (hCS hr).2))
  show G (v + t • (_ - v)) = v + t • (_ - v)
  rw [hval _ hyb t ht]
  simp only [Function.comp_apply]
  rw [hfix hmem, id, hiinv.1 hyb]

/-- **Reflections.**  A self-bijection of the link that changes the sign of the last coordinate in
a chart gives a bijection of the block that reverses the orientation. -/
theorem exists_reflectionCone {ρ : E → E}
    (hρ : IsPiecewiseAffineBijOn ρ ((derived K c hc).link {v}).space
      ((derived K c hc).link {v}).space)
    (hρq : ∀ y ∈ ((derived K c hc).link {v}).space,
      q (ρ y) = Function.update (q y) (Fin.last m) (-(q y (Fin.last m)))) :
    ∃ R : E → E, IsPiecewiseAffineBijOn R (dualCell (derived K c hc) c₁ {v})
        (dualCell (derived K c hc) c₁ {v}) ∧
      (∀ y ∈ (upperLink (derived K c hc) c₁ hc₁ {v}).space, ∀ t ∈ Icc (0 : ℝ) 1,
        R (v + t • (y - v)) = v + t • (i (ρ (eraseMap {v} hc₁ y)) - v)) ∧
      HasSign ω ω R (dualCell (derived K c hc) c₁ {v}) (-1) := by
  have hvD := singleton_mem_derived_of_vertex hv (hc := hc)
  have hE := isPiecewiseAffineBijOn_eraseMap_link hK hv hc₁
  obtain ⟨P₀, Q, hP₀, hP₀s, hconn, hQ, hne, hQval⟩ :=
    exists_chart_vertexCone (finite_derived hK) hvD (hq.comp hE)
  obtain ⟨R, hR, -, hval⟩ :=
    exists_vertexCone (finite_derived hK) hvD hvD hne (hi.comp (hρ.comp hE))
  obtain ⟨r, hr, hdet, hrval⟩ := exists_cubeReflection m
  refine ⟨R, hR, hval, hP₀s ▸ hasSign_neg_one_of_chart hK hKc ω hP₀ hconn
    (hP₀s ▸ (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.le) hQ
    (hP₀s.symm ▸ hR) hr hdet fun x hx ↦ ?_⟩
  obtain ⟨y, hy, t, ht, rfl⟩ := exists_radius hvD hne (hP₀s ▸ hx)
  have hy' : i (ρ (eraseMap {v} hc₁ y)) ∈ (upperLink (derived K c hc) c₁ hc₁ {v}).space :=
    hi.bijOn.mapsTo (hρ.bijOn.mapsTo (hE.bijOn.mapsTo hy))
  rw [hval y hy t ht, hQval y hy t ht]
  simp only [Function.comp_apply]
  rw [hQval _ hy' t ht]
  simp only [Function.comp_apply]
  rw [hiinv.2 (hρ.bijOn.mapsTo (hE.bijOn.mapsTo hy)), hρq _ (hE.bijOn.mapsTo hy)]
  ext j
  rw [hrval]
  rcases eq_or_ne j (Fin.last m) with rfl | h <;> simp [*]

end HandleCalculus
