/-
Triangles of a shadow on the rim of the block of an edge, and the manifold at an end.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.EdgeProduct
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.VertexBase
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.VertexGraph
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.LinkPairs.Edge

/-!
# The rim at an edge

On the rim around an edge a full subcomplex with space a simple polyhedron has one point for each
of its triangles there, and they become the centres of the triangles in the upper link of the
edge, at most three points of a sphere.

## Main results

* `HandleCalculus.eraseMap_centre`, `HandleCalculus.exists_centre_of_mem_upRim`: the points.
* `HandleCalculus.exists_upperLink_triangles`: the sphere and the triangles.
* `HandleCalculus.exists_vertexManifold`: the block of an end.
* `HandleCalculus.exists_rimFamily`: a bijection of the prism over the upper link, on the rim.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet space_restrict fullSet_derived
  isCentreMap_restrict)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c}
  {X : Set E} {σ : Finset E} {v w : E}

/-- Leaving out the centre on the centre of a chain through it. -/
theorem eraseMap_centre (hc₁ : IsCentreMap (derived K c hc) c₁) {r : Finset E}
    (hr : r ∈ (derived K c hc).faces) :
    eraseMap σ hc₁ (c₁ r) = c₁ (r.erase (c σ)) := by
  have hC : IsFaceChain (derived K c hc) (({r} : Finset (Finset E)).image fun q ↦ q) := by
    refine ⟨by simp [hr], by simp⟩
  have h := vertexMap_sum_smul hc₁ (I := {r}) (h := fun q ↦ q) hC (l := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) (by simp)
    (fun z ↦ c₁ ((invFunOn c₁ (derived K c hc).faces z).erase (c σ)))
  simp only [Finset.sum_singleton, one_smul, hc₁.injOn.leftInvOn_invFunOn hr] at h
  exact h

/-- The point of the rim for a larger face. -/
theorem centre_pair_mem_upRim (hc₁ : IsCentreMap (derived K c hc) c₁) (hσ : σ ∈ K.faces)
    {τ : Finset E} (hτ : τ ∈ K.faces) (hστ : σ ⊂ τ) :
    ({c σ, c τ} : Finset E) ∈ (derived K c hc).faces ∧
      c₁ {c σ, c τ} ∈ chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}}) ∧
      eraseMap σ hc₁ (c₁ {c σ, c τ}) = c τ := by
  have hne : c τ ≠ c σ := fun h ↦ hστ.ne (hc.injOn hτ hσ h).symm
  have hpair : ({c σ, c τ} : Finset E) ∈ (derived K c hc).faces := by
    refine mem_derived.2 ⟨{σ, τ}, ⟨by simp [hσ, hτ], fun a ha b hb ↦ ?_⟩,
      Finset.insert_nonempty _ _, by simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hστ.subset]
  refine ⟨hpair, mem_iUnion₂.2 ⟨{{c σ, c τ}}, ⟨⟨by simp [hpair], by simp⟩, ?_⟩, by simp⟩, ?_⟩
  · rw [Finset.coe_singleton, singleton_subset_iff]
    refine ⟨⟨by simp, fun q hq h ↦ ?_⟩, fun h ↦ hne (Finset.mem_singleton.1
      (mem_singleton_iff.1 h ▸ show c τ ∈ ({c σ, c τ} : Finset E) by simp))⟩
    rcases Finset.mem_insert.1 h with h | h
    · rw [hc.injOn hq hσ h]
    · rw [hc.injOn hq hτ (Finset.mem_singleton.1 h)]; exact hστ.subset
  · rw [eraseMap_centre hc₁ hpair, Finset.erase_insert (by simpa using hne.symm),
      hc₁.apply_singleton (singleton_mem_derived.2 ⟨τ, hτ, rfl⟩)]

omit [FiniteDimensional ℝ E] in
/-- **The points of the polyhedron on the rim.** -/
theorem exists_centre_of_mem_upRim (hfull : fullSet K X = X) (hX : IsClosedPLSimplePolyhedron X)
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hvw : v ≠ w)
    (he : ({v, w} : Finset E) ∈ K.faces) {u : E}
    (hu : u ∈ chainSet (derived K c hc) c₁ (upChains K c {v, w} \ {{c {v, w}}})) (huX : u ∈ X) :
    ∃ τ ∈ K.faces, {v, w} ⊂ τ ∧ (τ : Set E) ⊆ X ∧ u = c₁ {c {v, w}, c τ} := by
  set e : Finset E := {v, w}
  have hu' : u ∈ chainSet (derived K c hc) c₁ (upChains K c e \ {{c e}}) ∩ fullSet K X :=
    ⟨hu, hfull.symm ▸ huX⟩
  rw [fullSet_eq_chainSet_derived hc hc₁, chainSet_inter hc₁] at hu'
  obtain ⟨C, l, hC, hCS, -, -, hl1, rfl⟩ := exists_weights_of_mem_chainSet hc₁ hu'
  have key : ∀ r ∈ C, ∃ τ ∈ K.faces, e ⊂ τ ∧ (τ : Set E) ⊆ X ∧ τ.card = 3 ∧
      r = {c e, c τ} := by
    intro r hr
    obtain ⟨⟨hup, hne⟩, hX'⟩ := hCS hr
    obtain ⟨z, hz, hze⟩ := (ne_singleton_iff hup.1).1 hne
    obtain ⟨D, hD, -, rfl⟩ := mem_derived.1 (hC.1 r hr)
    have hlarge : ∀ τ ∈ D, τ ≠ e → e ⊂ τ ∧ (τ : Set E) ⊆ X ∧ τ.card = 3 := fun τ hτ hne' ↦ by
      have hsub := (hup.2 τ (hD.1 τ hτ) (Finset.mem_image_of_mem c hτ)).ssubset_of_ne hne'.symm
      have hτX := hX' τ (hD.1 τ hτ) (Finset.mem_image_of_mem c hτ)
      refine ⟨hsub, hτX, le_antisymm (card_le_three_of_subset hfull hX (hD.1 τ hτ) hτX) ?_⟩
      have := Finset.card_lt_card hsub
      simp only [e, Finset.card_pair hvw] at this
      omega
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨h₁, h₂, h₃⟩ := hlarge τ hτ fun h ↦ hze (by rw [h])
    refine ⟨τ, hD.1 τ hτ, h₁, h₂, h₃, Finset.Subset.antisymm (fun y hy ↦ ?_)
      (Finset.insert_subset hup.1 (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem c hτ)))⟩
    obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.1 hy
    rcases eq_or_ne τ' e with rfl | hne'
    · simp
    · obtain ⟨-, -, h₃'⟩ := hlarge τ' hτ' hne'
      rcases hD.2 τ hτ τ' hτ' with h | h
      · rw [Finset.eq_of_subset_of_card_le h (by omega)]; simp
      · rw [Finset.eq_of_subset_of_card_le h (by omega)]; simp
  obtain ⟨r₀, hr₀⟩ := Finset.nonempty_of_sum_ne_zero (hl1 ▸ one_ne_zero : ∑ r ∈ C, l r ≠ 0)
  obtain ⟨τ, hτ, h₁, h₂, -, rfl⟩ := key r₀ hr₀
  refine ⟨τ, hτ, h₁, h₂, ?_⟩
  rw [Finset.sum_congr rfl fun r hr ↦ show l r • c₁ r = l r • c₁ {c e, c τ} by
    obtain ⟨τ', hτ', h₁', -, -, rfl⟩ := key r hr
    obtain ⟨σ', hσ', -, -, -, he'⟩ := key _ hr₀
    have hne : c τ ≠ c e := fun h ↦ h₁.ne (hc.injOn hτ he h).symm
    have hne' : c τ' ≠ c e := fun h ↦ h₁'.ne (hc.injOn hτ' he h).symm
    rcases hC.2 _ hr _ hr₀ with h | h
    · rw [Finset.eq_of_subset_of_card_le h (by simp [hne.symm, hne'.symm])]
    · rw [← Finset.eq_of_subset_of_card_le h (by simp [hne.symm, hne'.symm])],
    ← Finset.sum_smul, hl1, one_smul]

/-- **The sphere at an edge and the centres of the triangles there.** -/
theorem exists_upperLink_triangles (hK : K.faces.Finite)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hfull : fullSet K X = X) (hvw : v ≠ w)
    (he : ({v, w} : Finset E) ∈ K.faces) (heX : (({v, w} : Finset E) : Set E) ⊆ X) :
    (∃ q : E → Fin 3 → ℝ,
      IsPiecewiseAffineBijOn q (upperLink K c hc {v, w}).space (Metric.sphere 0 1)) ∧
    c '' {τ ∈ K.faces | {v, w} ⊂ τ ∧ (τ : Set E) ⊆ X} ⊆ (upperLink K c hc {v, w}).space ∧
    (c '' {τ ∈ K.faces | {v, w} ⊂ τ ∧ (τ : Set E) ⊆ X}).Finite ∧
    (c '' {τ ∈ K.faces | {v, w} ⊂ τ ∧ (τ : Set E) ⊆ X}).ncard ≤ 3 := by
  have hvX : v ∈ X := heX (by simp)
  have heM : ({v, w} : Finset E) ∈ (restrict K X).faces := ⟨he, heX⟩
  obtain ⟨hq, hsub, hfin, hle⟩ := exists_upperLink_edge hX hvX hK
    (M := restrict K X) (fun _ h ↦ h.1) hvw.symm heM hc (isCentreMap_restrict hc)
    (.of_forall fun y ↦ Iff.rfl) (.of_forall fun y ↦ by rw [space_restrict, hfull])
  have hP : c '' {τ ∈ K.faces | {v, w} ⊂ τ ∧ (τ : Set E) ⊆ X} ⊆
      (upperLink (restrict K X) c (isCentreMap_restrict hc) {v, w}).space := by
    rintro _ ⟨τ, ⟨hτ, heτ, hτX⟩, rfl⟩
    exact (upperLink (restrict K X) c (isCentreMap_restrict hc) {v, w}).convexHull_subset_space
      (singleton_mem_upperLink (K := restrict K X) (hc := isCentreMap_restrict hc) ⟨hτ, hτX⟩ heτ)
      (subset_convexHull ℝ _ (by simp))
  exact ⟨hq, hP.trans hsub, hfin.subset hP, (ncard_le_ncard hP hfin).trans hle⟩

/-- **The block of a vertex of the polyhedron is a manifold.** -/
theorem exists_vertexManifold (hK : K.faces.Finite)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hfull : fullSet K X = X)
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hv : ({v} : Finset E) ∈ K.faces) (hvX : v ∈ X) :
    ∃ P : SimplicialComplex ℝ E, P.IsCombinatorialManifoldWithBoundary 4 ∧
      P.space = dualCell (derived K c hc) c₁ {v} := by
  have hvD : ({v} : Finset E) ∈ (derived K c hc).faces :=
    singleton_mem_derived.2 ⟨{v}, hv, hc.apply_singleton hv⟩
  have hKW : ∀ᶠ y in nhds v, y ∈ (derived K c hc).space ↔ y ∈ K.space :=
    .of_forall fun y ↦ by rw [(isSubdivision_derived hc).space_eq]
  have hMX : ∀ᶠ y in nhds v, y ∈ (restrict (derived K c hc) X).space ↔ y ∈ X :=
    .of_forall fun y ↦ by rw [space_restrict, fullSet_derived hc hfull]
  obtain ⟨q, -, hq, -⟩ := exists_linkPair_reflection hX hvX (finite_derived hK)
    (fun _ h ↦ h.1 : (restrict (derived K c hc) X).faces ⊆ (derived K c hc).faces)
    ⟨hvD, by simpa using hvX⟩ hKW hMX
  obtain ⟨P, -, hP, hPs, -⟩ := exists_chart_vertexCone (finite_derived hK) hvD
    (hq.comp (isPiecewiseAffineBijOn_eraseMap_link hK hv hc₁))
  exact ⟨P, hP, hPs⟩

omit [DecidableEq E] in
/-- **Carrying to the rim.**  A bijection of the prism over the upper link, the identity at the
bottom, gives one of the prism over the rim. -/
theorem exists_rimFamily {R S : Set E} {e i : E → E} (he : IsPiecewiseAffineBijOn e R S)
    (hi : IsPiecewiseAffineBijOn i S R) (hinv : InvOn i e R S) {H : E × ℝ → E × ℝ}
    (hH : IsPiecewiseAffineBijOn H (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ Icc (0 : ℝ) 1)) {χ ψ : E → E}
    (hH01 : ∀ x ∈ S, H (x, 0) = (x, 0) ∧ H (x, 1) = (ψ x, 1)) (hχR : MapsTo χ R R)
    (hψ : ∀ y ∈ R, ψ (e y) = e (χ y)) :
    IsPiecewiseAffineBijOn (Prod.map i id ∘ H ∘ Prod.map e id) (R ×ˢ Icc (0 : ℝ) 1)
        (R ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ R, (Prod.map i id ∘ H ∘ Prod.map e id) (y, (0 : ℝ)) = (y, 0)) ∧
      ∀ y ∈ R, (Prod.map i id ∘ H ∘ Prod.map e id) (y, (1 : ℝ)) = (χ y, 1) := by
  have hid : IsPiecewiseAffineBijOn (id : ℝ → ℝ) (Icc 0 1) (Icc 0 1) :=
    ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ ℝ) _, bijOn_id _⟩
  refine ⟨(IsPiecewiseAffineBijOn.prodMap' hi hid).comp
    (hH.comp (IsPiecewiseAffineBijOn.prodMap' he hid)), fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · simp only [Function.comp_apply, Prod.map_apply, id_eq, (hH01 _ (he.bijOn.mapsTo hy)).1,
      hinv.1 hy]
  · simp only [Function.comp_apply, Prod.map_apply, id_eq, (hH01 _ (he.bijOn.mapsTo hy)).2,
      hψ y hy, hinv.1 (hχR hy)]

end HandleCalculus
