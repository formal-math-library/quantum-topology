/-
Smoothing a homeomorphism of three-manifolds with boundary, keeping a compact part of the boundary
in an open part.
-/
import Canon.Bridge.Proofs.Sutured.CutSmoothing.Boundary
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Lemmas.BordismPresentation.Model.CollarStraighten
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph

/-!
# Smoothing a homeomorphism of three-manifolds with boundary

A homeomorphism of compact smooth three-manifolds with boundary which carries a compact set of
boundary points into an open set gives a diffeomorphism which does so too.  On the boundary the
homeomorphism is moved to a diffeomorphism in two stages: first near the compact set, inside the
preimage of the open set, then off the compact set.  The motion is put into a collar, the collars
are made to correspond, and the interior is smoothed with the boundary fixed.

Route: no triangulation is used.

## Main results

* `Manifold3.SmoothUniqueness.exists_motion_diffeomorph_mapsTo`: the two stages on a surface.
* `Manifold3.SmoothUniqueness.exists_diffeomorph_mapsTo_boundary`: the smoothing.
-/

open Set Function Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SmoothUniqueness

section Surface

variable {S S' : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S']
  [T2Space S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']

omit [T2Space S] [CompactSpace S] in
/-- A chart into the plane of complex numbers inside an open set about a point of it. -/
theorem exists_complexChart_subset {U : Set S} (hU : IsOpen U) {x : S} (hx : x ∈ U) :
    ∃ c : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) S ℂ ∞, x ∈ c.source ∧ c.source ⊆ U := by
  obtain ⟨Φ, hΦ⟩ := Canon.exists_complexChart x
  let e := Φ.toOpenPartialHomeomorph.restrOpen U hU
  exact ⟨{ toPartialEquiv := e.toPartialEquiv
           open_source := e.open_source
           open_target := e.open_target
           contMDiffOn_toFun := Φ.contMDiffOn.mono inter_subset_left
           contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left },
    ⟨hΦ, hx⟩, fun _ hy => hy.2⟩

/-- A homeomorphism of compact surfaces becomes, after a motion of the source, a diffeomorphism
which still carries a compact set into an open set. -/
theorem exists_motion_diffeomorph_mapsTo (b : S ≃ₜ S') {K : Set S} (hK : IsCompact K) {V : Set S'}
    (hV : IsOpen V) (hKV : MapsTo b K V) :
    ∃ (T : unitInterval → S → S) (φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S'), Continuous (fun p : unitInterval × S => T p.1 p.2) ∧
      (∀ s, Bijective (T s)) ∧ (∀ x, T 0 x = x) ∧ (∀ x, φ x = b (T 1 x)) ∧ MapsTo φ K V := by
  have hbV : IsOpen (b ⁻¹' V) := hV.preimage b.continuous
  obtain ⟨T, hT, hTb, hT0, hTfix, hTd⟩ := Canon.exists_motion_localDiffeomorphAt (J := 𝓡 2) b
    (K := ∅) (C := K) (U := b ⁻¹' V) isClosed_empty (fun x hx => absurd hx (notMem_empty x)) hK
    (fun x hx => exists_complexChart_subset hbV (hKV hx))
    (fun x _ => Canon.exists_complexChart (b x))
  have hT1 : Continuous (b ∘ T 1) :=
    b.continuous.comp (hT.comp (continuous_const.prodMk continuous_id))
  let b₁ : S ≃ₜ S' := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (b.bijective.comp (hTb 1))) hT1
  have hKV₁ : MapsTo (b ∘ T 1) K V := fun x hx => by
    by_contra h
    have hfix : T 1 (T 1 x) = T 1 x := hTfix 1 _ h
    exact h (show b (T 1 x) ∈ V by rw [(hTb 1).1 hfix]; exact hKV hx)
  obtain ⟨K₂, hK₂, hKK₂, hK₂r⟩ := exists_compact_between hK
    (Canon.isOpen_setOf_localDiffeomorphAt (J := 𝓡 2) (f := b ∘ T 1))
    fun x hx => hTd x (.inr hx)
  obtain ⟨T', hT', hT'b, hT'0, hT'fix, hT'd⟩ := Canon.exists_motion_localDiffeomorphAt (J := 𝓡 2)
    b₁ (K := K₂) (C := (interior K₂)ᶜ) (U := Kᶜ) hK₂.isClosed (fun x hx => hK₂r hx)
    isOpen_interior.isClosed_compl.isCompact
    (fun x hx => exists_complexChart_subset hK.isClosed.isOpen_compl fun h => hx (hKK₂ h))
    (fun x _ => Canon.exists_complexChart _)
  have hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (b₁ ∘ T' 1) := fun x => hT'd x (by
    by_cases h : x ∈ K₂
    · exact .inl h
    · exact .inr fun h' => h (interior_subset h'))
  refine ⟨fun s x => T s (T' s x), hf.diffeomorphOfBijective (b₁.bijective.comp (hT'b 1)),
    hT.comp (continuous_fst.prodMk hT'), fun s => (hTb s).comp (hT'b s),
    fun x => by simp only [hT'0, hT0], fun x => rfl, fun x hx => ?_⟩
  show b (T 1 (T' 1 x)) ∈ V
  rw [hT'fix 1 x fun h => h hx]
  exact hKV₁ hx

end Surface

section Boundary

variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N]

/-- **Smoothing with a compact set of boundary points kept in an open set.** -/
theorem exists_diffeomorph_mapsTo_boundary (g : M ≃ₜ N) {K : Set M} (hK : IsCompact K)
    (hKb : K ⊆ (𝓡∂ 3).boundary M) {V : Set N}
    (hV : IsOpen (Subtype.val ⁻¹' V : Set ((𝓡∂ 3).boundary N))) (hKV : MapsTo g K V) :
    ∃ G : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ N, MapsTo G K V := by
  have : CompactSpace N := g.compactSpace
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
    BoundaryChart.boundaryChartedSpace 3 M
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary N) :=
    BoundaryChart.boundaryChartedSpace 3 N
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) := BoundaryChart.isManifold_boundary 3 M
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary N) := BoundaryChart.isManifold_boundary 3 N
  have hgb := Brouwer.image_boundary_of_homeomorph (𝓡∂ 3) (𝓡∂ 3) g
  let b : (𝓡∂ 3).boundary M ≃ₜ (𝓡∂ 3).boundary N :=
    (g.image _).trans (Homeomorph.setCongr hgb)
  have hKc : IsCompact (Subtype.val ⁻¹' K : Set ((𝓡∂ 3).boundary M)) :=
    (hK.isClosed.preimage continuous_subtype_val).isCompact
  obtain ⟨T, φ, hT, hTb, hT0, hφ, hφK⟩ := exists_motion_diffeomorph_mapsTo b hKc hV
    fun x hx => hKV hx
  obtain ⟨c, hcl, hce, hc0, hci⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  obtain ⟨d, hdl, hde, hd0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := N)
  -- the motion in the collar
  let u : EuclideanHalfSpace 1 → unitInterval := fun t => projIcc (0 : ℝ) 1 zero_le_one (1 - halfLineCoord t)
  have hu : Continuous u := continuous_projIcc.comp (continuous_const.sub continuous_halfLineCoord)
  let E₀ : M → M := Function.extend c (fun p => c (p.1, T (u p.1) p.2)) id
  have hE₀c : ∀ p, E₀ (c p) = c (p.1, T (u p.1) p.2) := fun p => hce.injective.extend_apply _ _ p
  have hE₀o : ∀ x ∉ range c, E₀ x = x := fun x hx =>
    Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p, hp⟩
  have hfar : ∀ p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M, 1 ≤ halfLineCoord p.1 →
      E₀ (c p) = c p := fun p hp => by
    rw [hE₀c, show u p.1 = 0 from Subtype.ext (by simp [u, hp]), hT0]
  have hE₀ : Continuous E₀ := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      refine hce.continuousAt_iff.1 (Continuous.continuousAt ?_)
      rw [show E₀ ∘ c = fun p => c (p.1, T (u p.1) p.2) from funext hE₀c]
      exact hce.continuous.comp (continuous_fst.prodMk
        (hT.comp ((hu.comp continuous_fst).prodMk continuous_snd)))
    · have hcl' : IsClosed (c '' ({t | halfLineCoord t ≤ 1} ×ˢ univ)) :=
        (((isCompact_halfLineCoord_le 1).prod isCompact_univ).image hce.continuous).isClosed
      refine continuousAt_id.congr (eventually_of_mem
        (hcl'.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)) fun y hy => ?_)
      by_cases hy' : y ∈ range c
      · obtain ⟨p, rfl⟩ := hy'
        exact (hfar p (le_of_lt (not_le.1 fun h => hy ⟨p, ⟨h, trivial⟩, rfl⟩))).symm
      · exact (hE₀o y hy').symm
  have hE₀b : Bijective E₀ := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ range c <;> by_cases hy : y ∈ range c
      · obtain ⟨p, rfl⟩ := hx
        obtain ⟨q, rfl⟩ := hy
        rw [hE₀c, hE₀c] at h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hce.injective h)
        rw [show u p.1 = u q.1 from congrArg u h1] at h2
        exact congrArg c (Prod.ext h1 ((hTb _).1 h2))
      · obtain ⟨p, rfl⟩ := hx
        rw [hE₀c, hE₀o y hy] at h
        exact absurd ⟨_, h⟩ hy
      · obtain ⟨q, rfl⟩ := hy
        rw [hE₀c, hE₀o x hx] at h
        exact absurd ⟨_, h.symm⟩ hx
      · rwa [hE₀o x hx, hE₀o y hy] at h
    · by_cases hy : y ∈ range c
      · obtain ⟨⟨t, z⟩, rfl⟩ := hy
        obtain ⟨w, hw⟩ := (hTb (u t)).2 z
        exact ⟨c (t, w), by rw [hE₀c, hw]⟩
      · exact ⟨y, hE₀o y hy⟩
  let Eh : M ≃ₜ M := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective E₀ hE₀b) hE₀
  -- the collars corresponding
  let d' : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → N :=
    d ∘ ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr φ)
  have hd'e : IsOpenEmbedding d' := hde.comp
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr φ).toHomeomorph.isOpenEmbedding
  have hd'l : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ d' := fun p =>
    (Diffeomorph.isLocalDiffeomorph _ p).comp (𝓡∂ 3) N (hdl _)
  have h0 : ∀ y, (Eh.trans g) (c (halfLineMk 0, y)) = d' (halfLineMk 0, y) := fun y => by
    show g (E₀ (c (halfLineMk 0, y))) = d (halfLineMk 0, φ y)
    rw [hE₀c, hd0, hφ, show u (halfLineMk 0) = 1 from Subtype.ext (by simp [u]), hc0]
    rfl
  obtain ⟨H, hH, hHb, -, hH0, hH1⟩ :=
    BordismPresentation.Model.exists_isotopy_eq_collar hce hd'e (Eh.trans g) h0
  have hF : Continuous (H 1) := hH.comp (continuous_const.prodMk continuous_id)
  have hreg : ∀ p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M, halfLineCoord p.1 < 1 / 2 →
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (H 1) (c p) := fun p hp =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hcl p) (hd'l p)
      (((isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds
        hp : {q : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M | halfLineCoord q.1 < 1 / 2} ∈ 𝓝 p
        ) |> fun h => eventually_of_mem h fun q hq => hH1 q (le_of_lt hq))
  set P : Set M := c '' ({t | halfLineCoord t ≤ 1 / 4} ×ˢ univ)
  have hP : IsClosed P :=
    (((isCompact_halfLineCoord_le _).prod isCompact_univ).image hce.continuous).isClosed
  obtain ⟨R, hR, hRd⟩ := exists_isLocalDiffeomorphAt_interior (I := 𝓡∂ 3)
    finrank_euclideanSpace_fin hF (hHb 1).1 hP (by
      rintro _ ⟨p, hp, rfl⟩ -
      exact hreg p (lt_of_le_of_lt hp.1 (by norm_num)))
  have hloc : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (H 1 ∘ R) := fun x => by
    rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint x with hx | hx
    · exact hRd x hx
    · -- near a boundary point the motion of the interior is the identity
      set O : Set M := c '' ({t | halfLineCoord t < 1 / 4} ×ˢ univ)
      have hO : IsOpen O := hce.isOpenMap _
        ((isOpen_lt continuous_halfLineCoord continuous_const).prod isOpen_univ)
      have hxO : x ∈ O := ⟨(halfLineMk 0, ⟨x, hx⟩), ⟨by simp, trivial⟩, hc0 ⟨x, hx⟩⟩
      have hx' := hreg (halfLineMk 0, ⟨x, hx⟩) (by norm_num [halfLineCoord_mk_of_nonneg le_rfl])
      rw [hc0] at hx'
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hx'
        (eventually_of_mem (hO.mem_nhds hxO) ?_)
      rintro _ ⟨p, hp, rfl⟩
      exact (congrArg (H 1) (hR (.inr ⟨p, ⟨show halfLineCoord p.1 ≤ 1 / 4 from
        le_of_lt (show halfLineCoord p.1 < 1 / 4 from hp.1), trivial⟩, rfl⟩))).symm
  refine ⟨hloc.diffeomorphOfBijective ((hHb 1).comp R.bijective), fun x hx => ?_⟩
  show H 1 (R x) ∈ V
  rw [show R x = x from hR (.inl (hKb hx)), show x = c (halfLineMk 0, ⟨x, hKb hx⟩) from (hc0 ⟨x, hKb hx⟩).symm,
    hH0]
  show d (halfLineMk 0, φ ⟨x, hKb hx⟩) ∈ V
  rw [hd0]
  exact hφK hx

end Boundary

end Manifold3.SmoothUniqueness
