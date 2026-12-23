/-
Nice and admissible systems of curves on an embedded surface.
-/
import Canon.Other.Proofs.Floer.Heegaard.Domain
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Systems of curves carried to an embedded surface

A system of curves on a smooth surface, carried by an embedding `ι` into a space, gives two
sets of points on the surface `range ι`. The crossing charts of the system give crossing charts
of the two sets, its regions are carried to the regions, and its quadrants to the quarters.
So a nice system gives a nice diagram and an admissible one an admissible diagram.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CrossingChart.exists_isCrossingChart`.
* `Canon.Floer.Heegaard.CurveSystem.isNiceDiagram_of_isNice`.
* `Canon.Floer.Heegaard.CurveSystem.isAdmissibleDiagram_of_isAdmissible`.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem

/-- The plane is carried onto the open unit disc of the complex plane by a radial map that keeps
the two axes and the four open quadrants. -/
theorem exists_planeBallChart :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) ℂ,
      e.source = univ ∧ e.target = ball 0 1 ∧ e 0 = 0 ∧
        (∀ v, (e v).re = 0 ↔ v 0 = 0) ∧ (∀ v, (e v).im = 0 ↔ v 1 = 0) ∧
        ∀ (q : Fin 4) (v), e v ∈ HeegaardFloer.sector q ↔ v ∈ openQuadrant q := by
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let e := L.toHomeomorph.transOpenPartialHomeomorph
    (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ)
  have hpos : ∀ v, 0 < (√(1 + ‖L v‖ ^ 2))⁻¹ := fun v => by positivity
  have happ : ∀ v, e v = (√(1 + ‖L v‖ ^ 2))⁻¹ • L v := fun v => rfl
  have hL : ∀ v, (L v).re = v 0 ∧ (L v).im = v 1 := fun v => by
    constructor <;> simp [L]
  have htgt : e.target = ball 0 1 := OpenPartialHomeomorph.univUnitBall_target
  have hsrc : e.source = univ := by
    rw [Homeomorph.transOpenPartialHomeomorph_source]
    exact eq_univ_of_forall fun _ => mem_univ _
  have hscale : ∀ v, ∃ s : ℝ, 0 < s ∧ (e v).re = s * v 0 ∧ (e v).im = s * v 1 := fun v =>
    ⟨_, hpos v, by simp [happ, Complex.real_smul, (hL v).1],
      by simp [happ, Complex.real_smul, (hL v).2]⟩
  refine ⟨e, hsrc, htgt, by simp [happ], fun v => ?_, fun v => ?_, fun q v => ?_⟩
  · obtain ⟨s, hs, h0, -⟩ := hscale v
    simp [h0, hs.ne']
  · obtain ⟨s, hs, -, h1⟩ := hscale v
    simp [h1, hs.ne']
  · have hn : ‖e v‖ < 1 := by
      have := e.map_source (hsrc ▸ mem_univ v)
      rwa [htgt, mem_ball_zero_iff] at this
    obtain ⟨s, hs, h0, h1⟩ := hscale v
    fin_cases q
    · refine (Manifold3.mem_sector_zero_iff _).trans ?_
      simp [openQuadrant, quadrant, hn, h0, h1, hs]
    · refine (Manifold3.mem_sector_one_iff _).trans ?_
      simp [openQuadrant, quadrant, hn, h0, h1, hs, mul_neg_iff, hs.not_gt]
    · refine (Manifold3.mem_sector_two_iff _).trans ?_
      simp [openQuadrant, quadrant, hn, h0, h1, hs, mul_neg_iff, hs.not_gt]
    · refine (Manifold3.mem_sector_three_iff _).trans ?_
      simp [openQuadrant, quadrant, hn, h0, h1, hs, mul_neg_iff, hs.not_gt]

variable {X : Type*} [TopologicalSpace X] {m k : ℕ} {H : CurveSystem X m k}
variable {M : Type*} [TopologicalSpace M] {ι : X → M}

omit [TopologicalSpace X] [TopologicalSpace M] in
/-- The image of the complement of the curves is the surface without the images of the
curves. -/
theorem image_complement (hι : Injective ι) :
    ι '' H.complement = range ι \ (ι '' H.alphaUnion ∪ ι '' H.betaUnion) := by
  rw [complement, image_compl_eq_range_sdiff_image hι, image_union]

omit [TopologicalSpace M] in
/-- The set of the region of a point is the component of that point in the complement. -/
theorem regionSet_mk {y : X} (hy : y ∈ H.complement) :
    H.regionSet (ConnectedComponents.mk ⟨y, hy⟩) = connectedComponentIn H.complement y := by
  rw [regionSet, connectedComponentIn_eq_image hy]
  congr 1
  exact connectedComponents_preimage_singleton

/-- An embedding carries the components of the surface cut along a set to those of the image. -/
theorem connectedComponentIn_range_sdiff (hι : IsEmbedding ι) (A : Set X) {y : X} (hy : y ∉ A) :
    connectedComponentIn (range ι \ ι '' A) (ι y) = ι '' connectedComponentIn Aᶜ y := by
  rw [← image_compl_eq_range_sdiff_image hι.injective]
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have hsub := connectedComponentIn_subset (ι '' Aᶜ) (ι y)
    have hpre : IsPreconnected (ι ⁻¹' connectedComponentIn (ι '' Aᶜ) (ι y)) := by
      rw [← hι.toIsInducing.isPreconnected_image,
        image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))]
      exact isPreconnected_connectedComponentIn
    obtain ⟨u, -, rfl⟩ := hsub hx
    refine mem_image_of_mem _ (hpre.subset_connectedComponentIn
      (mem_connectedComponentIn (mem_image_of_mem ι hy)) (fun z hz => ?_) hx)
    exact hι.injective.mem_set_image.1 (hsub hz)
  · exact ((isPreconnected_connectedComponentIn.image _
      hι.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hy))
      (image_mono (connectedComponentIn_subset _ _)))

/-- An embedding carries the regions of a system to the regions of the image. -/
theorem image_regionSet (hι : IsEmbedding ι) {y : X} (hy : y ∈ H.complement) :
    ι '' H.regionSet (ConnectedComponents.mk ⟨y, hy⟩) =
      connectedComponentIn (range ι \ (ι '' H.alphaUnion ∪ ι '' H.betaUnion)) (ι y) := by
  rw [regionSet_mk hy, ← image_union]
  exact (connectedComponentIn_range_sdiff hι _ hy).symm

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {o : ManifoldOrientation (𝓡 2) X}

/-- A crossing chart of a system gives a crossing chart of the images of the curves, whose
quarters are the images of the quadrants. -/
theorem CrossingChart.exists_isCrossingChart (hι : IsEmbedding ι) {p : X}
    (c : H.CrossingChart o p) :
    ∃ c', Manifold3.IsCrossingChart (range ι) (ι '' H.alphaUnion) (ι '' H.betaUnion) (ι p) c' ∧
      ∀ q : Fin 4, HeegaardFloer.cornerSet c' q = ι '' (c.chart.symm '' openQuadrant q) := by
  obtain ⟨e, hes, het, he0, here, heim, heq⟩ := exists_planeBallChart
  let c' : OpenPartialHomeomorph (range ι) ℂ :=
    hι.toHomeomorph.symm.transOpenPartialHomeomorph (c.chart.trans e)
  have hsymm : ∀ z, ((c'.symm z : range ι) : M) = ι (c.chart.symm (e.symm z)) := fun z => rfl
  have htgt : c'.target = ball 0 1 := by
    simp [c', het, c.target_eq]
  have hev : ∀ z ∈ ball (0 : ℂ) 1, e (e.symm z) = z := fun z hz => e.right_inv (het.symm ▸ hz)
  have hinv : ∀ v, e.symm (e v) = v := fun v => e.left_inv (hes.symm ▸ mem_univ v)
  refine ⟨c', ⟨htgt, ?_, fun z hz => ⟨?_, ?_⟩⟩, fun q => ?_⟩
  · rw [hsymm, ← he0, hinv, c.symm_zero]
  · rw [hsymm, hι.injective.mem_set_image, c.alpha_iff _ (c.symm_mem_source _),
      c.chart.right_inv (c.mem_target _), ← heim, hev z hz]
  · rw [hsymm, hι.injective.mem_set_image, c.beta_iff _ (c.symm_mem_source _),
      c.chart.right_inv (c.mem_target _), ← here, hev z hz]
  · ext x
    simp only [HeegaardFloer.cornerSet, mem_image, hsymm]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨_, ⟨e.symm z, ?_, rfl⟩, rfl⟩
      rw [← heq, hev z (mem_ball_zero_iff.2 hz.1)]
      exact hz
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨e v, (heq q v).2 hv, by rw [hinv]⟩

/-- The points of an open quadrant of a crossing chart lie off the curves. -/
theorem CrossingChart.symm_mem_complement_of_mem_openQuadrant {p : X} (c : H.CrossingChart o p)
    {q : Fin 4} {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ openQuadrant q) :
    c.chart.symm v ∈ H.complement :=
  c.symm_mem_complement (fun h => by simp [openQuadrant, h] at hv)
    fun h => by simp [openQuadrant, h] at hv

/-- A quadrant lies in the image of a region exactly when the coefficient of the chain of the
region in it is one. -/
theorem quadrantMult_regionChain (hι : IsEmbedding ι) {p : X} (c : H.CrossingChart o p)
    (q : Fin 4) {y : X} (hy : y ∈ H.complement)
    [Decidable (ι '' (c.chart.symm '' openQuadrant q) ⊆
      ι '' H.regionSet (ConnectedComponents.mk ⟨y, hy⟩))] :
    H.quadrantMult o c (H.regionChain (ConnectedComponents.mk ⟨y, hy⟩)) q =
      if ι '' (c.chart.symm '' openQuadrant q) ⊆
        ι '' H.regionSet (ConnectedComponents.mk ⟨y, hy⟩) then 1 else 0 := by
  have hq := c.symm_mem_complement_of_mem_openQuadrant (quadrant_mem_openQuadrant q)
  have hiff : ι '' (c.chart.symm '' openQuadrant q) ⊆
      ι '' H.regionSet (ConnectedComponents.mk ⟨y, hy⟩) ↔
      (ConnectedComponents.mk ⟨_, hq⟩ : H.Region) = ConnectedComponents.mk ⟨y, hy⟩ := by
    rw [image_subset_image_iff hι.injective]
    constructor
    · intro h
      obtain ⟨z, hz, hzv⟩ := h (mem_image_of_mem _ (quadrant_mem_openQuadrant q))
      rw [mem_preimage, mem_singleton_iff] at hz
      rw [← hz]
      exact congrArg _ (Subtype.ext hzv.symm)
    · intro h
      rw [← h, regionSet_mk hq]
      exact ((convex_openQuadrant q).isPreconnected.image _
        c.continuous_symm.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (quadrant_mem_openQuadrant q))
        (by rintro _ ⟨v, hv, rfl⟩; exact c.symm_mem_complement_of_mem_openQuadrant hv)
  classical
  simp only [quadrantMult, mult, dif_pos hq, regionChain]
  exact if_congr hiff.symm rfl rfl

/-- A polygon with `2 n` corners of the system is carried to a polygon with `2 n` corners. -/
theorem isPolygonRegion_image (hι : IsEmbedding ι) (ht : H.IsTransverse o)
    (hfin : H.crossings.Finite) {n : ℕ} {y : X} (hy : y ∈ H.complement)
    (h : H.IsPolygonRegion o n (ConnectedComponents.mk ⟨y, hy⟩)) :
    Manifold3.IsPolygonRegion (range ι) (ι '' H.alphaUnion) (ι '' H.betaUnion) (2 * n)
      (connectedComponentIn (range ι \ (ι '' H.alphaUnion ∪ ι '' H.betaUnion)) (ι y)) := by
  classical
  obtain ⟨⟨e⟩, -, hsum⟩ := h
  rw [← image_regionSet hι hy]
  refine ⟨⟨ι y, ?_, image_regionSet hι hy⟩, ?_, ?_⟩
  · rw [← image_complement hι.injective]
    exact mem_image_of_mem ι hy
  · exact ⟨((hι.homeomorphImage _).symm.trans e).trans
      ((Homeomorph.unitBall.symm.trans
        Complex.orthonormalBasisOneI.repr.symm.toHomeomorph).trans Homeomorph.unitBall)⟩
  have hcr : ι '' H.alphaUnion ∩ ι '' H.betaUnion = ι '' H.crossings :=
    (image_inter hι.injective).symm
  have hpre : ∀ p' : ↥(ι '' H.alphaUnion ∩ ι '' H.betaUnion), ∃ p : H.crossings, ι p = p' := by
    rintro ⟨p', hp'⟩
    rw [hcr] at hp'
    obtain ⟨p, hp, rfl⟩ := hp'
    exact ⟨⟨p, hp⟩, rfl⟩
  choose P hP using hpre
  have c : ∀ p : H.crossings, H.CrossingChart o (p : X) := fun p => (ht p p.2).some
  choose c' hc' hcorner using fun p => (c p).exists_isCrossingChart hι
  refine ⟨fun p' => c' (P p'), fun p' => by rw [← hP p']; exact hc' (P p'), ?_⟩
  have := hfin.fintype
  let R := H.regionSet (ConnectedComponents.mk ⟨y, hy⟩)
  let f : ↥(ι '' H.alphaUnion ∩ ι '' H.betaUnion) × ZMod 4 → H.crossings × Fin 4 :=
    fun d => (P d.1, d.2)
  have hmap : Bijective f := by
    have hPbij : Bijective P := by
      refine ⟨fun p q hpq => Subtype.ext ?_, fun p => ?_⟩
      · rw [← hP p, ← hP q, hpq]
      · exact ⟨⟨ι p, by rw [hcr]; exact mem_image_of_mem ι p.2⟩,
          Subtype.ext (hι.injective (hP _))⟩
    exact hPbij.prodMap (bijective_id (α := Fin 4))
  let s : Finset (H.crossings × Fin 4) := Finset.univ.filter fun d =>
    ι '' ((c d.1).chart.symm '' openQuadrant d.2) ⊆ ι '' R
  have hs : {d : ↥(ι '' H.alphaUnion ∩ ι '' H.betaUnion) × ZMod 4 |
      HeegaardFloer.cornerSet (c' (P d.1)) d.2 ⊆ ι '' R} =
      f ⁻¹' (↑s : Set (H.crossings × Fin 4)) := by
    ext d
    have h2 : HeegaardFloer.cornerSet (c' (P d.1)) d.2 =
        ι '' ((c (P d.1)).chart.symm '' openQuadrant (show Fin 4 from d.2)) :=
      hcorner (P d.1) d.2
    show HeegaardFloer.cornerSet (c' (P d.1)) d.2 ⊆ ι '' R ↔
      (P d.1, (show Fin 4 from d.2)) ∈ s
    rw [h2, Finset.mem_filter]
    exact ⟨fun hd => ⟨Finset.mem_univ _, hd⟩, fun hd => hd.2⟩
  have hcard : (s.card : ℤ) = 2 * n := by
    rw [← hsum, finsum_mem_eq_finite_toFinset_sum _ hfin]
    have h1 : ∀ p : H.crossings, H.cornerSum o (H.regionChain (ConnectedComponents.mk ⟨y, hy⟩)) p =
        ∑ q : Fin 4, if ι '' ((c p).chart.symm '' openQuadrant q) ⊆ ι '' R
          then (1 : ℤ) else 0 := fun p => by
      rw [cornerSum_eq (c p)]
      exact Finset.sum_congr rfl fun q _ => quadrantMult_regionChain hι (c p) q hy
    rw [Finset.sum_subtype hfin.toFinset (fun x => hfin.mem_toFinset)]
    simp only [h1]
    rw [← Fintype.sum_prod_type' (f := fun (p : H.crossings) q =>
      if ι '' ((c p).chart.symm '' openQuadrant q) ⊆ ι '' R then (1 : ℤ) else 0),
      Finset.sum_boole]
  rw [hs, encard_preimage_of_injective_subset_range hmap.1 (by simp [hmap.2.range_eq]),
    encard_coe_eq_coe_finsetCard]
  exact_mod_cast hcard

/-- A nice system, carried by an embedding, gives a nice diagram. -/
theorem isNiceDiagram_of_isNice (hι : IsEmbedding ι) (ht : H.IsTransverse o)
    (hfin : H.crossings.Finite) (hn : H.IsNice o) {n : ℕ} {α β : Fin n → Circle → M} {b : Set M}
    (hα : Manifold3.circleSet α = ι '' H.alphaUnion)
    (hβ : Manifold3.circleSet β = ι '' H.betaUnion) (hb : ι '' range H.base ⊆ b) :
    Manifold3.IsNiceDiagram (range ι) α β b := by
  intro x hx hd
  rw [hα, hβ] at hx hd ⊢
  rw [← image_complement hι.injective] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  refine (hn (ConnectedComponents.mk ⟨y, hy⟩) fun i hi => ?_).imp
    (isPolygonRegion_image hι ht hfin hy) (isPolygonRegion_image hι ht hfin hy)
  refine disjoint_left.1 hd ?_ (hb (mem_image_of_mem ι (mem_range_self i)))
  rw [← image_regionSet hι hy]
  exact mem_image_of_mem ι hi

/-- An admissible system, carried by an embedding, gives an admissible diagram. -/
theorem isAdmissibleDiagram_of_isAdmissible (hι : IsEmbedding ι) (ht : H.IsTransverse o)
    (ha : H.IsAdmissible o) {n : ℕ} {α β : Fin n → Circle → M} {b : Set M}
    (hα : Manifold3.circleSet α = ι '' H.alphaUnion)
    (hβ : Manifold3.circleSet β = ι '' H.betaUnion) (hb : ι '' range H.base ⊆ b) :
    Manifold3.IsAdmissibleDiagram (range ι) α β b := by
  intro φ hφ h0 x hx
  rw [hα, hβ] at hφ h0 hx
  choose rep hrep using ConnectedComponents.surjective_coe (α := H.complement)
  let Φ : H.Chain := fun R => φ (ι (rep R : X))
  have hmult : ∀ y (hy : y ∈ H.complement), Φ (ConnectedComponents.mk ⟨y, hy⟩) = φ (ι y) := by
    intro y hy
    have hy' : ι y ∈ range ι \ (ι '' H.alphaUnion ∪ ι '' H.betaUnion) := by
      rw [← image_complement hι.injective]
      exact mem_image_of_mem ι hy
    refine hφ.1 _ hy' _ ?_
    rw [← image_regionSet hι hy]
    exact mem_image_of_mem ι ⟨_, hrep _, rfl⟩
  have hmem : ∀ y ∈ H.complement, ι y ∈ range ι \ (ι '' H.alphaUnion ∪ ι '' H.betaUnion) :=
    fun y hy => by
      rw [← image_complement hι.injective]
      exact mem_image_of_mem ι hy
  have hΦ : H.IsPeriodicDomain o Φ := by
    refine ⟨fun p hp => ?_, fun i => ?_⟩
    · let c := (ht p hp).some
      obtain ⟨c', hc', hcorner⟩ := c.exists_isCrossingChart hι
      have hq : ∀ q : Fin 4, H.quadrantMult o c Φ q = φ (ι (c.chart.symm (quadrant q))) := by
        intro q
        have := c.symm_mem_complement_of_mem_openQuadrant (quadrant_mem_openQuadrant q)
        simp only [quadrantMult, mult, dif_pos this]
        exact hmult _ this
      have hsum := hφ.2.2 (ι p) ⟨mem_image_of_mem ι hp.1, mem_image_of_mem ι hp.2⟩ c' hc'
        (fun j => ι (c.chart.symm (quadrant j))) fun j => by
          refine (Set.ext_iff.1 (hcorner j) _).2 ?_
          exact mem_image_of_mem ι (mem_image_of_mem _ (quadrant_mem_openQuadrant _))
      rw [Manifold3.sum_neg_one_pow_mul_quarter
        (fun j => φ (ι (c.chart.symm (quadrant j))))] at hsum
      rw [alphaVertexBoundary_eq c, hq, hq, hq, hq]
      exact (by linear_combination -hsum)
    · by_cases h : H.base i ∈ H.complement
      · rw [mult, dif_pos h, hmult _ h]
        exact hφ.2.1 _ (hb (mem_image_of_mem ι (mem_range_self i)))
      · rw [mult, dif_neg h]
  have hzero := ha Φ hΦ fun R => h0 _ (hmem _ (rep R).2)
  rw [← image_complement hι.injective] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [← hmult y hy, hzero]
  rfl

end Canon.Floer.Heegaard.CurveSystem

end
