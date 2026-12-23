import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Manifold3.TubularBoundaryBicollar
import Canon.Lemmas.Manifold3.TubularBoundaryCover
import Canon.Manifold3.EssentialSurface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComponentInheritance
import Mathlib.Topology.Homotopy.Lifting

/-!
# Spherical components of essential surfaces are two-sided

A spherical component of an essential surface is two-sided: when the surface is one-sided the
double cover by its tubular boundary splits over the sphere, and the separate sheet gives the
bicollar.

## Main results

* `Manifold3.TubularBoundary.isTwoSided_image_of_isClopen`.
* `Manifold3.IsEssentialSurface.isTwoSided_connectedComponentIn_of_sphere`.
-/

open Set Topology Metric

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S D : Set M}

/-- A bicollar of a compact set that misses the boundary can be shortened to one that misses the
boundary, so the set is two-sided. -/
theorem isTwoSided_of_bicollar_of_disjoint_boundary [T2Space M] {C : Set M} (hC : IsCompact C)
    (hB : IsClosed (TopManifold.boundary 3 M)) (hd : Disjoint C (TopManifold.boundary 3 M))
    (H : C × Icc (-1 : ℝ) 1 → M) (hH : IsEmbedding H)
    (h0 : ∀ (x : C) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → H (x, t) = x)
    (hn : range H ∈ 𝓝ˢ C) : IsTwoSided C := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := C))
    (isCompact_singleton (x := (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1)))
    (hB.isOpen_compl.preimage hH.continuous) (by
      rintro ⟨x, t⟩ ⟨-, rfl⟩
      show H (x, _) ∉ _
      rw [h0 x _ rfl]
      exact disjoint_left.1 hd x.2)
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv _ (singleton_subset_iff.1 hv0)
  set η : ℝ := min (δ / 2) 1 with hη
  have hη0 : 0 < η := lt_min (half_pos hδ) one_pos
  let sc : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 := fun t => ⟨η * t, by
    have h1 : |η * (t : ℝ)| ≤ 1 * 1 := by
      rw [abs_mul, abs_of_pos hη0]
      exact mul_le_mul (min_le_right _ _) (abs_le.2 t.2) (abs_nonneg _) zero_le_one
    exact abs_le.1 (h1.trans_eq (one_mul 1))⟩
  have hscc : Continuous sc := by fun_prop
  have hsci : Function.Injective sc := fun s t h => Subtype.ext
    (mul_left_cancel₀ hη0.ne' (congrArg Subtype.val h))
  have hmiss : ∀ p : C × Icc (-1 : ℝ) 1, H (p.1, sc p.2) ∉ TopManifold.boundary 3 M := fun p =>
    huv ⟨hu (mem_univ _), hδv (by
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
      show |η * (p.2 : ℝ) - 0| < δ
      rw [sub_zero, abs_mul, abs_of_pos hη0]
      calc η * |(p.2 : ℝ)| ≤ η * 1 := mul_le_mul_of_nonneg_left (abs_le.2 p.2.2) hη0.le
        _ < δ := by linarith [min_le_left (δ / 2) 1])⟩
  refine isTwoSided_iff.2 ⟨fun p => H (p.1, sc p.2),
    hH.comp (IsEmbedding.id.prodMap (hscc.isClosedEmbedding hsci).isEmbedding),
    fun x t ht => h0 x _ (by show η * (t : ℝ) = 0; simp [ht]), ?_, ?_⟩
  · obtain ⟨O, hO, hOpre⟩ := hH.isInducing.isOpen_iff.1
      ((isOpen_Iio.preimage (continuous_abs.comp (continuous_subtype_val.comp continuous_snd))) :
        IsOpen ((fun p : C × Icc (-1 : ℝ) 1 => |(p.2 : ℝ)|) ⁻¹' Iio η))
    refine mem_nhdsSet_iff_exists.2 ⟨O ∩ interior (range H), hO.inter isOpen_interior, ?_, ?_⟩
    · intro x hx
      refine ⟨?_, subset_interior_iff_mem_nhdsSet.2 hn hx⟩
      have : ((⟨x, hx⟩ : C), (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1)) ∈ H ⁻¹' O := by
        rw [hOpre]
        simpa using hη0
      simpa [h0] using this
    · rintro _ ⟨hqO, hq⟩
      obtain ⟨p, rfl⟩ := interior_subset hq
      have hp : |(p.2 : ℝ)| < η := (hOpre.subset hqO : _)
      refine ⟨(p.1, ⟨p.2 / η, ?_⟩), ?_⟩
      · rw [mem_Icc, le_div_iff₀ hη0, div_le_iff₀ hη0]
        constructor <;> linarith [abs_lt.1 hp]
      · show H (p.1, sc _) = H p
        congr 1
        exact Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ hη0.ne'))
  · exact fun x t => iff_of_false (hmiss (x, t)) (disjoint_left.1 hd x.2)

namespace TubularBoundary

/-- A part of the tubular boundary that is clopen, moved off itself by the exchange and over a
compact set away from the boundary gives a two-sided set. -/
theorem isTwoSided_image_of_isClopen [T2Space M] [CompactSpace M]
    (hB : IsClosed (TopManifold.boundary 3 M)) (hD : IsClosed D) {τ : D → D}
    {h : D × unitInterval → M} (hτ : Continuous τ) (hfix : ∀ x, τ x ≠ x) (hh : Continuous h)
    (hcl : IsClosedMap h) (h1 : ∀ x, h (x, 1) = x)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hfr : frontier (range h) = D) {D₀ : Set D} (hD₀ : IsClopen D₀)
    (hdisj : ∀ x ∈ D₀, τ x ∉ D₀)
    (hd : Disjoint ((fun x => h (x, 0)) '' D₀) (TopManifold.boundary 3 M)) :
    IsTwoSided ((fun x => h (x, 0)) '' D₀) := by
  obtain ⟨H, hH, h0, hn, -⟩ := exists_bicollar hD hτ hfix hh hcl h1 hinj
    (range_foot_subset_interior h1 hinj hfr) hD₀ hdisj
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  exact isTwoSided_of_bicollar_of_disjoint_boundary
    (hD₀.isClosed.isCompact.image (hh.comp (Continuous.prodMk_left 0))) hB hd H hH h0 hn

end TubularBoundary

/-- A spherical component of a surface misses the boundary of the manifold. -/
theorem disjoint_connectedComponentIn_boundary_of_sphere
    (hM : TopManifold.IsTopologicalManifold 3 M) (hS : IsProperlyEmbeddedSurface S) {x : M}
    (hx : x ∈ S) (g : connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Disjoint (connectedComponentIn S x) (TopManifold.boundary 3 M) := by
  refine disjoint_left.2 fun y hy hyB => ?_
  have hS2 := TopManifold.IsProperSubmanifold.isTopologicalManifold hS hM
  have hinc := (hS2.toOther.isOpenEmbedding_inclusion_component hx).isLocalHomeomorph
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hsph : TopManifold.boundary 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = ∅ :=
    TopManifold.boundary_eq_empty_of_chartedSpace
  have h2 : inclusion (connectedComponentIn_subset S x) ⟨y, hy⟩ ∈ TopManifold.boundary 2 S :=
    (TopManifold.IsProperSubmanifold.mem_boundary_subtype_iff hS _).2 hyB
  have h3 := (TopManifold.mem_boundary_iff_of_isLocalHomeomorph g.isLocalHomeomorph _).2
    ((TopManifold.mem_boundary_iff_of_isLocalHomeomorph hinc _).1 h2)
  rw [hsph] at h3
  exact h3

/-- A spherical component of an essential surface of a compact 3-manifold is two-sided. -/
theorem IsEssentialSurface.isTwoSided_connectedComponentIn_of_sphere [T2Space M] [CompactSpace M]
    (hS : IsEssentialSurface S) {x : M} (hx : x ∈ S)
    (g : connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Canon.IsTwoSided (connectedComponentIn S x) := by
  obtain ⟨hp, -, -, hone, hM⟩ := hS
  have hS2 := TopManifold.IsProperSubmanifold.isTopologicalManifold hp hM
  by_cases h2 : IsTwoSided S
  · exact (h2.toOther hM hS2).connectedComponentIn hS2.toOther hx
  set C := connectedComponentIn S x
  have hd := disjoint_connectedComponentIn_boundary_of_sphere hM hp hx g
  have hB : IsClosed (TopManifold.boundary 3 M) := by
    rw [hM.boundary_eq_other]
    exact Canon.isClosed_manifoldBoundary
  have hCm : TopManifold.IsTopologicalManifold 2 C :=
    .ofOther (hS2.toOther.connectedComponentIn hx)
  refine IsTwoSided.toOther ?_ hM hCm
  obtain ⟨D, ⟨τ, h, hτ, hfix, hh, hcl, h1, hinj, hrS, hfr, -⟩, hDp, -⟩ := hone h2
  have hD : IsClosed D := hDp.2.1
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  let p := TubularBoundary.proj h hrS
  have hcov := TubularBoundary.isCoveringMap_proj hD hτ hfix hh hcl hinj hrS
  let ι : C → S := inclusion (connectedComponentIn_subset S x)
  have hι : IsOpenEmbedding ι := hS2.toOther.isOpenEmbedding_inclusion_component hx
  let f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, S) :=
    ⟨ι ∘ g.symm, hι.continuous.comp g.symm.continuous⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  let a₀ := g ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨d₀, hd₀⟩ := TubularBoundary.surjective_proj (h := h) hrS (f a₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts f a₀ d₀ hd₀
  have hFp : ∀ a, p (F a) = f a := congrFun hF
  let D₀ : Set D := range F
  have hdisj : ∀ d ∈ D₀, τ d ∉ D₀ := by
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have hab : f a = f b := by
      rw [← hFp, ← hFp, hb]
      exact (TubularBoundary.proj_tau hinj hrS (F a)).symm
    have : a = b := g.symm.injective (hι.injective hab)
    exact hfix (F a) (by rw [← hb, this])
  have hopen : IsOpen D₀ := by
    have hpre : D₀ = p ⁻¹' range ι \ τ '' D₀ := by
      ext d
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨⟨g.symm a, (hFp a).symm⟩, ?_⟩
        rintro ⟨e, he, hed⟩
        exact hdisj e he (hed ▸ mem_range_self a)
      · rintro ⟨⟨c, hc⟩, hnot⟩
        have he : p (F (g c)) = p d := by
          rw [hFp, ← hc]
          simp [f]
        rcases (TubularBoundary.proj_eq_proj_iff hinj hrS).1 he with h' | h'
        · exact ⟨g c, h'.symm⟩
        · exact absurd ⟨F (g c), mem_range_self _, h'.symm⟩ hnot
    rw [hpre]
    exact (hι.isOpen_range.preimage (TubularBoundary.continuous_proj hh hrS)).sdiff
      ((isCompact_range F.continuous).image hτ).isClosed
  have himg : (fun d => h (d, 0)) '' D₀ = C := by
    ext y
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      have := congrArg Subtype.val (hFp a)
      show (p (F a) : M) ∈ C
      rw [this]
      exact (g.symm a).2
    · intro hy
      refine ⟨F (g ⟨y, hy⟩), mem_range_self _, ?_⟩
      have := congrArg Subtype.val (hFp (g ⟨y, hy⟩))
      exact this.trans (by simp [f, ι])
  rw [← himg]
  exact TubularBoundary.isTwoSided_image_of_isClopen hB hD hτ hfix hh hcl h1 hinj hfr
    ⟨(isCompact_range F.continuous).isClosed, hopen⟩ hdisj (himg ▸ hd)

end Manifold3

end
