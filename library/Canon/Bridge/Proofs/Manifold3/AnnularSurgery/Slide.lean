/-
A least surface reaches the part of the boundary to which an annulus of the cut side runs.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.CircleLift
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.FromSide
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Minimal
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Parallel
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.SurfaceFamily

/-!
# Sliding a lifted surface along an annulus

Let a surface be least in a surgery-closed family for the complexity relative to an open part `O` of
the boundary, and let an annulus of the cut side run from `O` to the parallel of the surface on one
side. In the universal cover the lifted annulus is a strip kept by a deck transformation `δ`. Then
the lifted surface at the far end of the strip meets a lifted component of `O` that `δ` keeps.

Route: the annulus gives an annular surgery of a parallel surface; as that is least its core is
homotopic in it to a rim circle inside `O`; lift the homotopies from the far end of the strip.

## Main results

* `Canon.CutFrame.exists_lift_in_part_of_annulus`
-/

noncomputable section

open Set Function Topology unitInterval
open scoped Manifold ContDiff Real

namespace Canon

/-- A deck transformation carries the component of a point in a preimage to that of its image. -/
theorem smul_connectedComponentIn_preimage {M W : Type*} [TopologicalSpace M]
    [TopologicalSpace W] {p : W → M} (δ : deckTransformations p) (A : Set M) {w : W}
    (hw : p w ∈ A) :
    (δ • ·) '' connectedComponentIn (p ⁻¹' A) w = connectedComponentIn (p ⁻¹' A) (δ • w) := by
  have h := δ.1.image_connectedComponentIn (show w ∈ p ⁻¹' A from hw)
  have hpre : δ.1 '' (p ⁻¹' A) = p ⁻¹' A := by
    rw [δ.1.image_eq_preimage_symm]
    ext y
    simp only [mem_preimage]
    rw [← δ.2, δ.1.apply_symm_apply]
  rwa [hpre] at h

namespace CutFrame

open NormalSurfaces.Haken.Hierarchy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M} (D : CutFrame S)
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- **The surface at the end of a lifted annulus reaches a lifted part fixed with it.** -/
theorem exists_lift_in_part_of_annulus (hor : IsOrientableManifold 3 M) {Q : Set M → Prop}
    (hQ : IsSurgeryClosed Q) (hSQ : Q S)
    {O : Set M} (hO : IsOpen (Subtype.val ⁻¹' O : Set (manifoldBoundary 3 M)))
    (hthin : ∀ R ∈ rims S, R ⊆ O → ∀ (s : S) (t), (s : M) ∈ R → D.slab (s, t) ∈ O)
    (hmin : ∀ U : Set M, Q U → cuspComplexity O S ≤ cuspComplexity O U)
    {ι : Y → M} {ρ : M → Y} (hι : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ ι) (hρι : LeftInverse ρ ι)
    (hρ : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ ρ (range ι))
    (hmem : ∀ y, 1 / 2 ≤ D.cutFunction (ι y))
    (hopen : IsOpen (Subtype.val ⁻¹' range ι : Set {x // 1 / 2 ≤ D.cutFunction x}))
    (hbd : ∀ y, y ∈ manifoldBoundary 3 Y ↔ D.cutFunction (ι y) = 1 / 2)
    {A : Set Y} (hA : IsSmoothTwoSidedSurface A) (E : Circle × I ≃ₜ ↥A)
    (hE : ∀ q, (E q : Y) ∈ manifoldBoundary 3 Y ↔ q.2 = 0 ∨ q.2 = 1) {e : ℝ}
    (he : e = 1 ∨ e = -1)
    (h₀ : ∀ u, ι (E (u, 0)) ∉ D.slab '' {q | |(q.2 : ℝ)| ≤ 3 / 2})
    (hfoot : ∀ u, D.proj (ι (E (u, 0))) ∈ O)
    (h₁ : ∀ u, ι (E (u, 1)) ∈
      D.slab '' {q | 0 < e * q.2} \ D.collar '' {q | (q.2 : ℝ) ≤ D.depth})
    {W : Type} [TopologicalSpace W] {p : W → M} (hp : IsUniversalCover p) (F : C(I × ℝ, W))
    (hF : ∀ z, p (F z) = ι (E (Circle.exp z.2, z.1))) {δ : deckTransformations p}
    (hδ : ∀ z, δ • F z = F (z.1, z.2 + 2 * π)) (hord : ¬ IsOfFinOrder δ) :
    ∃ z, p z ∈ S ∩ O ∧
      (δ • ·) '' connectedComponentIn (p ⁻¹' O) z = connectedComponentIn (p ⁻¹' O) z ∧
      ∃ ν : Path (F (1, 0)) z, ∀ u, p (ν u) ∈ D.slab '' {q | 0 ≤ e * q.2} := by
  obtain ⟨hA₁, U, f, hU, hf, hAf, hreg⟩ := hA
  have hS := hQ.isCutSurface hSQ
  obtain ⟨r, B, V, her, hr32, hrc, hsm, hV, hBV, -, hside, hfeet, H, hH0, hH1, hHmem⟩ :=
    D.exists_annularSlab_of_annulus hS.1.1 hι hρι hρ hmem hopen hbd hU hf hA₁ hAf hreg E hE he h₀
      hO hfoot h₁
  have hr : |r| < 3 := hr32.trans (by norm_num)
  have hr0 : r ≠ 0 := fun h => by simp [h] at her
  obtain ⟨hLsm, hLinj, hLc, hLb, -⟩ := D.isCutSurface_levelSurface hS hr32.le
  -- lift the homotopy to the core
  let H₁ : C(I × Circle, M) := H.comp ⟨fun q => (σ q.1, q.2), by fun_prop⟩
  obtain ⟨G₁, hG₁, hG₁0, hG₁δ⟩ := hp.exists_lift_circleHomotopy H₁
    (Λ₀ := ⟨fun t => F (1, t), by fun_prop⟩) (δ := δ) (fun t => by
      show p (F (1, t)) = H (σ 0, Circle.exp t)
      rw [symm_zero, hH1, hF]) (fun t => hδ (1, t))
  let Λ₁ : C(ℝ, W) := ⟨fun t => G₁ (1, t), by fun_prop⟩
  have hΛ₁ : ∀ t, p (Λ₁ t) = B.core (Circle.exp t) := fun t => by
    show p (G₁ (1, t)) = _
    rw [hG₁]
    show H (σ 1, Circle.exp t) = _
    rw [symm_one, hH0]
  have hcore : ∀ u, Injective (FundamentalGroup.map B.core u) :=
    hp.injective_map_of_lift B.core hΛ₁ (fun t => hG₁δ (1, t)) hord
  -- the rim of the least parallel
  obtain ⟨R', hR', hR'O, γ, hγR, ⟨Hγ⟩⟩ :=
    B.exists_rim_homotopic_core_of_le_component hor hLsm hLc hLb hLinj hsm hcore
      (P := O) (fun s u => hfeet u _) fun hinj hbd => by
        obtain ⟨y, hy, hQy⟩ := hQ.component (hQ.levelSurface hSQ D hr32.le) hsm hinj hbd
          fun f θ hθ hθf => D.exists_lift_compl_surgered hr0 hr hLsm.1 B hV hBV hside f hθ hθf
        exact ⟨y, hy, (D.cuspComplexity_levelSurface_le hor hS hr32.le hthin).trans (hmin _ hQy)⟩
  let H₂ : C(I × Circle, M) := ⟨fun q => (Hγ q : M), by fun_prop⟩
  obtain ⟨G₂, hG₂, hG₂0, hG₂δ⟩ := hp.exists_lift_circleHomotopy H₂ (Λ₀ := Λ₁) (δ := δ)
    (fun t => by
      show p (Λ₁ t) = (Hγ (0, Circle.exp t) : M)
      rw [hΛ₁, Hγ.apply_zero]
      rfl) (fun t => hG₁δ (1, t))
  have hend : ∀ t, p (G₂ (1, t)) = γ (Circle.exp t) := fun t => by
    rw [hG₂]
    show (Hγ (1, Circle.exp t) : M) = _
    rw [Hγ.apply_one]
  -- the rim circle of the surface under it
  rw [D.rims_levelSurface hr] at hR'
  obtain ⟨R, hR, rfl⟩ := hR'
  have hRO : R ⊆ O := (D.levelRim_subset_iff hor hS hr32.le hthin (hmin _ (hQ.levelSurface hSQ D hr32.le)) hR hr).1 hR'O
  obtain ⟨s, hs, hsγ⟩ := hγR 1
  simp only [D.levelHomeomorph_apply] at hsγ
  have hrI : ∀ τ : I, r * (1 - (τ : ℝ)) ∈ Ioo (-3 : ℝ) 3 := fun τ => abs_lt.1 <| by
    rw [abs_mul, abs_of_nonneg (by linarith [τ.2.2] : (0 : ℝ) ≤ 1 - τ)]
    exact (mul_le_of_le_one_right (abs_nonneg r) (by linarith [τ.2.1])).trans_lt hr
  let c : C(I, M) := ⟨fun τ => D.slab (s, ⟨r * (1 - τ), hrI τ⟩),
    D.isOpenEmbedding.continuous.comp (by fun_prop)⟩
  have hc0 : c 0 = p (G₂ (1, 0)) := by
    rw [hend, Circle.exp_zero, ← hsγ]
    simp [c]
  set L := hp.isCoveringMap.liftPath c (G₂ (1, 0)) hc0
  have hL : ∀ τ, p (L τ) = c τ := congrFun (hp.isCoveringMap.liftPath_lifts c _ hc0)
  have hL0 : L 0 = G₂ (1, 0) := hp.isCoveringMap.liftPath_zero c _ hc0
  have hc1 : c 1 = (s : M) := by
    rw [← D.slab_zero s]
    show D.slab _ = D.slab _
    congr 2
    exact Subtype.ext (by simp)
  have hcO : ∀ τ, c τ ∈ O := fun τ => hthin R hR hRO s _ hs
  refine ⟨L 1, ?_, ?_, ?_⟩
  · rw [hL]
    exact ⟨hc1 ▸ s.2, hcO 1⟩
  · have hline : IsPreconnected (range fun t => G₂ (1, t)) := isPreconnected_range (by fun_prop)
    have hlineO : range (fun t => G₂ (1, t)) ⊆ p ⁻¹' O := range_subset_iff.2 fun t => by
      show p (G₂ (1, t)) ∈ O
      rw [hend]
      exact hR'O (hγR _)
    have h1 := hline.subset_connectedComponentIn (mem_range_self 0) hlineO
    have h2 : connectedComponentIn (p ⁻¹' O) (L 1) =
        connectedComponentIn (p ⁻¹' O) (G₂ (1, 0)) := by
      refine (connectedComponentIn_eq ?_).symm
      rw [← hL0]
      exact (isPreconnected_range L.continuous).subset_connectedComponentIn (mem_range_self 0)
        (range_subset_iff.2 fun τ => by show p (L τ) ∈ O; rw [hL]; exact hcO τ) (mem_range_self 1)
    rw [h2, smul_connectedComponentIn_preimage δ O (hlineO (mem_range_self 0)), hG₂δ]
    exact (connectedComponentIn_eq (h1 (mem_range_self (0 + 2 * π)))).symm
  · let ν₁ : Path (F (1, 0)) (Λ₁ 0) :=
      ⟨⟨fun u => G₁ (u, 0), by fun_prop⟩, hG₁0 0, rfl⟩
    let ν₂ : Path (Λ₁ 0) (G₂ (1, 0)) := ⟨⟨fun u => G₂ (u, 0), by fun_prop⟩, hG₂0 0, rfl⟩
    let ν₃ : Path (G₂ (1, 0)) (L 1) := ⟨L, hL0, rfl⟩
    refine ⟨(ν₁.trans ν₂).trans ν₃, fun u => ?_⟩
    have hu : ((ν₁.trans ν₂).trans ν₃) u ∈ range ((ν₁.trans ν₂).trans ν₃) := mem_range_self u
    simp only [Path.trans_range] at hu
    rcases hu with (⟨τ, hτ⟩ | ⟨τ, hτ⟩) | ⟨τ, hτ⟩ <;> rw [← hτ]
    · show p (G₁ (τ, 0)) ∈ _
      rw [hG₁]
      obtain ⟨⟨q, hq, hqe⟩, -⟩ := hHmem (σ τ, Circle.exp 0)
      exact ⟨q, (show 0 < e * (q.2 : ℝ) from hq).le, hqe⟩
    · show p (G₂ (τ, 0)) ∈ _
      rw [hG₂]
      obtain ⟨q, hq, hqe⟩ := (Hγ (τ, Circle.exp 0)).2
      refine ⟨q, ?_, hqe⟩
      show 0 ≤ e * (q.2 : ℝ)
      rw [show (q.2 : ℝ) = r from hq]
      exact her.le
    · show p (L τ) ∈ _
      rw [hL]
      refine ⟨_, ?_, rfl⟩
      show 0 ≤ e * (r * (1 - (τ : ℝ)))
      rw [← mul_assoc]
      exact mul_nonneg her.le (by linarith [τ.2.2])

end CutFrame

end Canon

end
