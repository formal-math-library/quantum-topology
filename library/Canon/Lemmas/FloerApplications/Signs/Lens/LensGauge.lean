/-
Diagonal gauges along discs that move one point in a lens.
-/
import Canon.Lemmas.FloerApplications.Signs.Lens.BoxFrames
import Canon.Lemmas.FloerApplications.Signs.Lens.DiagonalFrames

/-!
# Gauges along discs in a lens

A disc between the tori of two families moves one point in a lens and fixes the others.  Frames of
the tori that are multiples of the velocities of the circles along the disc have a diagonal gauge
there.  The other circles may cross the lens.

## Main definitions and results

* `FarFloer.Signs.IsLensBox`: a lens and the points that stay fixed.
* `FarFloer.Signs.IsLensBox.exists_isDiagonal_gauge`: the gauge.
-/

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Disjoint compact pieces in charts, all but the one with the index `i` at most a common point of
the two circles with their index. -/
structure IsLensBox (a b : Fin d → Circle → S) (i : Fin d) (C : Fin d → Set S) : Prop where
  isCompact : ∀ k, IsCompact (C k)
  disjoint : Pairwise (Disjoint on C)
  exists_chart : ∀ k, ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, C k ⊆ φ.source
  subset_lower : ∀ k, k ≠ i → C k ⊆ range (a k)
  subset_upper : ∀ k, k ≠ i → C k ⊆ range (b k)
  subsingleton : ∀ k, k ≠ i → (C k).Subsingleton

variable [RiemannSurface S] [Nonempty S] {a b c : Fin d → Circle → S} {i : Fin d}
  {C : Fin d → Set S}

/-- A tuple with one point in each piece has the point on each circle in the piece with its
index. -/
theorem apply_torusParam_mem (hc : IsCurveFamily c) (hC : ∀ k, k ≠ i → C k ⊆ range (c k))
    {q : SymmetricProductSpace S d} (hq : q ∈ torus (range ∘ c)) (hqC : q ∈ boxSet C) (k : Fin d) :
    c k (torusParam c q k) ∈ C k := by
  obtain ⟨P, hP, rfl⟩ := hqC
  rw [apply_torusParam_of_mem hc (fun k hk => hC k hk (hP k)) hq]
  exact hP k

/-- Points of a torus have the same parameter on a circle that contains a piece with one point. -/
theorem torusParam_eq_of_subsingleton (hc : IsCurveFamily c)
    (hC : ∀ k, k ≠ i → C k ⊆ range (c k)) {j : Fin d} (hj : (C j).Subsingleton)
    {q q' : SymmetricProductSpace S d} (hq : q ∈ torus (range ∘ c)) (hqC : q ∈ boxSet C)
    (hq' : q' ∈ torus (range ∘ c)) (hqC' : q' ∈ boxSet C) :
    torusParam c q j = torusParam c q' j :=
  hc.injective j (hj (apply_torusParam_mem hc hC hq hqC j) (apply_torusParam_mem hc hC hq' hqC' j))

/-- A tuple of a torus is that of its points on the circles. -/
theorem mk_torusParam (hc : IsCurveFamily c) {q : SymmetricProductSpace S d}
    (hq : q ∈ torus (range ∘ c)) :
    (SymmetricProductSpace.mk fun k => c k (torusParam c q k)) = q := by
  obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hq
  rw [torusParam_apply hc]

omit [Nonempty S] in
/-- The pieces have disjoint neighbourhoods in charts. -/
theorem IsLensBox.exists_isOpen (h : IsLensBox a b i C) :
    ∃ (U : Fin d → Set S) (φ : Fin d → OpenPartialHomeomorph S ℂ), (∀ k, IsOpen (U k)) ∧
      Pairwise (Disjoint on U) ∧ (∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) ∧
      (∀ k, U k ⊆ (φ k).source) ∧ ∀ k, C k ⊆ U k := by
  choose φ hφ hC using h.exists_chart
  obtain ⟨s, hs, hsd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun k => 𝓝ˢ (C k))
    fun k l hkl => separatedNhds_iff_disjoint.1
      (SeparatedNhds.of_isCompact_isCompact (h.isCompact k) (h.isCompact l) (h.disjoint hkl))
  exact ⟨fun k => interior (s k) ∩ (φ k).source, φ,
    fun k => isOpen_interior.inter (φ k).open_source, fun k l hkl =>
      (hsd hkl).mono (fun q hq => interior_subset hq.1) fun q hq => interior_subset hq.1,
    hφ, fun k q hq => hq.2, fun k q hq => ⟨subset_interior_iff_mem_nhdsSet.2 (hs k) hq, hC k hq⟩⟩

variable {x y : SymmetricProductSpace S d}
  {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y}
  {r : StripRep d (SymmetricProductSpace S d)}
  {F : FramedTori (d := d) (torus (range ∘ a)) (torus (range ∘ b))}
  {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **A diagonal gauge along a disc in a lens.** -/
theorem IsLensBox.exists_isDiagonal_gauge (h : IsLensBox a b i C) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b)
    (hI : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b))
      (complexPath d (SymmetricProductSpace S d))) (hr : r.IsOver φ)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexPath d (SymmetricProductSpace S d)) u)
    (hmap : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p))
    (hlin : r.IsLinearization (complexPath d (SymmetricProductSpace S d)))
    (hC : ∀ p ∈ strip, r.map p ∈ boxSet C) (hx : x ∈ boxSet C) (hy : y ∈ boxSet C)
    {μ ν : Fin d → Circle → ℝ} (hα : ∀ σ, (∀ k, a k (σ k) ∈ C k) → ∀ v,
      F.frameα (SymmetricProductSpace.mk fun k => a k (σ k)) v =
        torusVector SymmetricProductSpace.mk a σ fun k => μ k (σ k) * v k)
    (hβ : ∀ σ, (∀ k, b k (σ k) ∈ C k) → ∀ v,
      F.frameβ (SymmetricProductSpace.mk fun k => b k (σ k)) v =
        torusVector SymmetricProductSpace.mk b σ fun k => ν k (σ k) * v k)
    (hangle : ∀ j, j ≠ i → F.angle y j = F.angle x j) (hG : IsGauge F r x y 0 G) :
    ∃ G', IsGauge F r x y 0 G' ∧ IsDiagonal (gaugePotential r G') := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d) := IsManifold.real_of_complex _
  obtain ⟨U, χ, hU, hUd, hχ, hUs, hCU⟩ := h.exists_isOpen
  obtain ⟨e, hO, he, heb, hev⟩ := exists_boxFrames hU hUd hχ hUs
  obtain ⟨hxT, hyT⟩ := mem_inter_of_isOver hr
  have hCO : boxSet C ⊆ boxSet U := image_mono fun P hP k => hCU k (hP k)
  refine FarFloer.Signs.exists_isDiagonal_gauge hI hr hu hmap hlin hO he (fun q hq => (heb q hq).2)
    (fun q hq => (heb q hq).1) hCO hC hx hy hG (i := i)
    (a := fun q k => chartVelocity (χ k) (a k) (torusParam a q k) * μ k (torusParam a q k))
    (b := fun q k => chartVelocity (χ k) (b k) (torusParam b q k) * ν k (torusParam b q k))
    (fun q hq v => ?_)
    (fun q hq v => ?_) fun j hj => ⟨?_, hangle j hj, fun t => ⟨?_, ?_⟩⟩
  · have h1 := mk_torusParam ha hq.1
    have h2 := apply_torusParam_mem ha h.subset_lower hq.1 hq.2
    have h3 := hev a _ ha (fun k => hCU k (h2 k)) fun k => μ k (torusParam a q k) * v k
    have h4 := hα (torusParam a q) h2 v
    rw [h1] at h3 h4
    rw [h4, h3]
    funext k
    simp [mul_assoc]
  · have h1 := mk_torusParam hb hq.1
    have h2 := apply_torusParam_mem hb h.subset_upper hq.1 hq.2
    have h3 := hev b _ hb (fun k => hCU k (h2 k)) fun k => ν k (torusParam b q k) * v k
    have h4 := hβ (torusParam b q) h2 v
    rw [h1] at h3 h4
    rw [h4, h3]
    funext k
    simp [mul_assoc]
  · rw [torusParam_eq_of_subsingleton hb h.subset_upper (h.subsingleton j hj) hyT.2 hy hxT.2 hx]
  · rw [torusParam_eq_of_subsingleton ha h.subset_lower (h.subsingleton j hj)
      (map_edge_mem hr t).1 (hC _ ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩) hxT.1 hx]
  · rw [torusParam_eq_of_subsingleton hb h.subset_upper (h.subsingleton j hj)
      (map_edge_mem hr t).2 (hC _ ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩) hxT.2 hx]

end FarFloer.Signs

end
