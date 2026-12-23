/-
A bordism near arcs and squares pictured in the cube.
-/
import Canon.Bridge.Proofs.CGP.State.Thickening.Picture
import Canon.DefectTQFT.Proofs.GraphDrawing.SpaceMap

/-!
# A bordism near arcs and squares pictured in the cube

In a bordism of surfaces let arcs and squares reach the boundary in given points only, and there
along the lines of the collars.  A neighbourhood of them embeds in space, orientation preserving,
with the squares upright, the inner points in the open cube and the collars near the given points
going to products with the two faces.

## Main definitions

* `DefectTQFT.GraphDrawing.PiecesPicture`: such an embedding.

## Main results

* `DefectTQFT.GraphDrawing.exists_piecesPicture`
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open Canon Canon.GraphSplitting CGP.Bridge
open RibbonGraphB (openCube openSquare)

namespace DefectTQFT.GraphDrawing

variable {X Y : Canon.ClosedOrientedManifold 2}

/-- An embedding into space of a neighbourhood of a subset `A` of a bordism, with squares `sq`
in it and points `a`, `b` of the two surfaces where it meets the boundary: orientation preserving,
with upright squares and the inner points of `A` in the open cube, and near the points a product
of a chart of the surface with the height. -/
structure PiecesPicture {ι μ ν : Type*} (B : Canon.Bordism X Y) (A : Set B.carrier)
    (sq : ι → ℝ × ℝ → B.carrier) (a : μ → X.carrier) (b : ν → Y.carrier) where
  /-- The embedding, which matters on `dom` only. -/
  map : B.carrier → EuclideanSpace ℝ (Fin 3)
  /-- The open set on which it is an embedding. -/
  dom : Set B.carrier
  isOpen_dom : IsOpen dom
  image_subset : A ⊆ dom
  contMDiffOn : ContMDiffOn (collarModel 2) (𝓡 3) ∞ map dom
  injOn : InjOn map dom
  bijective : ∀ x ∈ dom, Bijective (mfderiv (collarModel 2) (𝓡 3) map x)
  preserves : ∀ x ∈ dom, (collarModel 2).IsInteriorPoint x →
    PreservesOrientationAt B.orientation (standardOrientation 3) map x
  upward : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, 0 < fderiv ℝ (map ∘ sq c) q (0, 1) 2
  mem_openCube : ∀ x ∈ A, (collarModel 2).IsInteriorPoint x →
    Knot.coords3 (map x) ∈ openCube
  /-- The positions of the incoming points on the bottom face. -/
  bottom : μ → ℝ × ℝ
  /-- The positions of the outgoing points on the top face. -/
  top : ν → ℝ × ℝ
  bottom_injective : Injective bottom
  top_injective : Injective top
  bottom_mem : ∀ j, bottom j ∈ openSquare
  top_mem : ∀ j, top j ∈ openSquare
  /-- The factor from collar heights to heights in the cube. -/
  scale : ℝ
  scale_pos : 0 < scale
  bottom_product : ∀ j, ∃ (g : ℝ × ℝ → X.carrier) (U : Set (ℝ × ℝ)) (d : ℝ),
    IsOpen U ∧ bottom j ∈ U ∧ 0 < d ∧ scale * d < 1 ∧ g (bottom j) = a j ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (bottom j) ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (bottom j)) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g U ∧ InjOn g U ∧
      ∀ q ∈ U, ∀ u ∈ Ico (0 : ℝ) d,
        B.inCollar (g q, Canon.Manifold.halfLineMk u) ∈ dom ∧
          Knot.coords3 (map (B.inCollar (g q, Canon.Manifold.halfLineMk u))) =
            (q.1, q.2, scale * u)
  top_product : ∀ j, ∃ (g : ℝ × ℝ → Y.carrier) (U : Set (ℝ × ℝ)) (d : ℝ),
    IsOpen U ∧ top j ∈ U ∧ 0 < d ∧ scale * d < 1 ∧ g (top j) = b j ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (top j) ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (top j)) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g U ∧ InjOn g U ∧
      ∀ q ∈ U, ∀ u ∈ Ico (0 : ℝ) d,
        B.outCollar (g q, Canon.Manifold.halfLineMk u) ∈ dom ∧
          Knot.coords3 (map (B.outCollar (g q, Canon.Manifold.halfLineMk u))) =
            (q.1, q.2, 1 - scale * u)

variable {B : Canon.Bordism X Y}

/-- A neighbourhood of arcs and squares in a bordism that run straight into points of the boundary
has a picture in the cube. -/
theorem exists_piecesPicture {σ μ ν : Type*} [Finite σ] [Finite μ] [Finite ν] {n : ℕ}
    {γ₀ : σ → ℝ → B.carrier} {sq : Fin n → ℝ × ℝ → B.carrier} {A : Set B.carrier}
    {pI : μ → X.carrier} {pO : ν → Y.carrier}
    (hA : A = (⋃ i, γ₀ i '' Icc 0 1) ∪ ⋃ c, sq c '' Icc (0 : ℝ × ℝ) 1)
    (hγ₀ : ∀ i, ContMDiffOn 𝓘(ℝ) (collarModel 2) ∞ (γ₀ i) (Icc 0 1))
    (hsq : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) (collarModel 2) ∞ (sq c))
    (himm : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      Injective (differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) (sq c) p))
    (hinj : InjOn (fun p : Fin n × (ℝ × ℝ) => sq p.1 p.2) {p | p.2 ∈ Icc (0 : ℝ × ℝ) 1})
    (hpI : Injective pI) (hpO : Injective pO)
    (hPI : ∀ k, B.inCollar (pI k, 0) ∈ A) (hQO : ∀ k, B.outCollar (pO k, 0) ∈ A)
    (hcI : ∀ k c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, sq c p ≠ B.inCollar (pI k, 0))
    (hcO : ∀ k c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, sq c p ≠ B.outCollar (pO k, 0))
    (hnI : ∀ k, ∀ᶠ q in 𝓝 ((pI k, 0) : X.Collar), B.inCollar q ∈ A → q.1 = pI k)
    (hnO : ∀ k, ∀ᶠ q in 𝓝 ((pO k, 0) : Y.Collar), B.outCollar q ∈ A → q.1 = pO k) :
    Nonempty (PiecesPicture B A sq pI pO) := by
  classical
  obtain ⟨D, j, sI, sO, hj, hji, hjb, hjo, hsI, hsO, hjI, hjO, hsIr, hsOr⟩ :=
    B.exists_closed_superspace
  obtain ⟨N, D₀, hN, hTN, hD, hDinj, hDpos⟩ :=
    exists_spaceMap_pieces D.orientation
      (γ := fun i => j ∘ γ₀ i) (fun i => hj.comp_contMDiffOn (hγ₀ i))
      (sq := fun c => j ∘ sq c) (fun c => hj.comp (hsq c))
      (fun c p hp => by
        show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (j ∘ sq c) p)
        rw [mfderiv_comp p (hj.mdifferentiableAt (by simp))
          ((hsq c p).mdifferentiableAt (by simp))]
        exact (hjb _).injective.comp (himm c p hp))
      (fun x hx y hy h => hinj hx hy (hji h))
  have hD' : ∀ x ∈ N, Bijective (mfderiv (𝓡 3) (𝓡 3) D₀ x) := fun x hx => (hDpos x hx).bijective
  set O : Set B.carrier := j ⁻¹' N
  have hOo : IsOpen O := hN.preimage hj.continuous
  have hGO : A ⊆ O := by
    rw [hA]
    rintro x (hx | hx) <;> obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
    · exact hTN (Or.inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩))
    · exact hTN (Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩))
  have hsqA : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, sq c q ∈ A := fun c q hq =>
    hA ▸ Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)
  set Θ : B.carrier → EuclideanSpace ℝ (Fin 3) := D₀ ∘ j
  have hΘ : ContMDiffOn (collarModel 2) (𝓡 3) ∞ Θ O := hD.comp hj.contMDiffOn fun _ h => h
  have hΘi : InjOn Θ O := fun x hx y hy h => hji (hDinj hx hy h)
  -- the curves
  have hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ₀ i t ∈ A := fun i t ht =>
    hA ▸ Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  have hex : ∀ i, ∃ γ, ContDiff ℝ ∞ γ ∧ EqOn γ (Θ ∘ γ₀ i) (Icc (0 : ℝ) 1) :=
    fun i => Canon.exists_contDiff_eqOn_Icc zero_lt_one (contMDiffOn_iff_contDiffOn.1
      (hΘ.comp (hγ₀ i) fun t ht => hGO (hmem i t ht)))
  choose γ hγ hγe using hex
  have hex' : ∀ c, ∃ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ f ∧ EqOn f (Θ ∘ sq c) (Icc (0 : ℝ × ℝ) 1) := fun c =>
    exists_contDiff_eqOn_compact (hOo.preimage (hsq c).continuous)
      (contMDiffOn_iff_contDiffOn.1 (hΘ.comp (hsq c).contMDiffOn fun _ h => h))
      isCompact_Icc fun q hq => hGO (hsqA c q hq)
  choose f hf hfe using hex'
  have hcov : covered γ f = Θ '' A := by
    rw [hA, image_union, image_iUnion, image_iUnion, covered]
    refine congrArg₂ (· ∪ ·) (iUnion_congr fun i => ?_) (iUnion_congr fun c => ?_)
    · exact (hγe i).image_eq.trans (image_comp _ _ _)
    · exact (hfe c).image_eq.trans (image_comp _ _ _)
  have hu0 : Canon.Manifold.halfLineMk 0 = 0 := Canon.Manifold.halfLineMk_of_nonpos le_rfl
  have hxI : ∀ k, sI (pI k, 0) ∈ N := fun k => by
    rw [← hjI _ _ le_rfl, hu0]
    exact hGO (hPI k)
  have hxO : ∀ k, sO (pO k, 0) ∈ N := fun k => by
    rw [← hjO _ _ le_rfl, hu0]
    exact hGO (hQO k)
  choose bI hbI hbI' using fun k => exists_positive_germ hN hD hD' hsI (pI k) (hxI k) false
  choose bO hbO hbO' using fun k => exists_positive_germ hN hD hD' hsO (pO k) (hxO k) true
  let top : μ ⊕ ν → Bool := Sum.elim (fun _ => false) fun _ => true
  let e : μ ⊕ ν → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    Sum.elim
      (fun k w => D₀ (sI (pointChart (bI k) (pI k) (w 0, w 1),
        (if false then -1 else 1) * w 2)))
      fun k w => D₀ (sO (pointChart (bO k) (pO k) (w 0, w 1), (if true then -1 else 1) * w 2))
  have he0I : ∀ k, e (Sum.inl k) 0 = Θ (B.inCollar (pI k, 0)) := fun k => by
    have : pointChart (bI k) (pI k) (0, 0) = pI k := pointChart_zero _ _
    simp [e, Θ, this, ← hjI _ _ le_rfl, hu0]
  have he0O : ∀ k, e (Sum.inr k) 0 = Θ (B.outCollar (pO k, 0)) := fun k => by
    have : pointChart (bO k) (pO k) (0, 0) = pO k := pointChart_zero _ _
    simp [e, Θ, this, ← hjO _ _ le_rfl, hu0]
  -- near its end point the graph is on the line
  have hline : ∀ {Z : Canon.ClosedOrientedManifold 2} (x : Z.carrier) (b : Bool),
      ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), pointChart b x q = x → q = 0 := by
    intro Z x b
    have h2 : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), chartAt (EuclideanSpace ℝ (Fin 2)) x x +
        planeCoords b q ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x).target :=
      (continuous_const.add (planeCoords b).continuous).continuousAt.eventually_mem
        ((chartAt (EuclideanSpace ℝ (Fin 2)) x).open_target.mem_nhds
          (by simp [mem_chart_source]))
    filter_upwards [h2] with q hq2 hq
    have h := congrArg (chartAt (EuclideanSpace ℝ (Fin 2)) x) hq
    simp only [pointChart, OpenPartialHomeomorph.right_inv _ hq2] at h
    exact (planeCoords b).map_eq_zero_iff.1 (add_eq_left.1 h)
  have hxy : Tendsto (fun w : EuclideanSpace ℝ (Fin 3) => ((w 0, w 1) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)).tendsto' _ _ (by simp)
  have hG : ∀ k, ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), e k w ∈ covered γ f →
      w 0 = 0 ∧ w 1 = 0 ∧ 0 ≤ (if top k then -1 else 1) * w 2 := by
    rw [hcov]
    rintro (k | k)
    · have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 3) =>
          sI (pointChart (bI k) (pI k) (w 0, w 1), (if false then -1 else 1) * w 2)) 0 := by
        refine hsI.contMDiff.continuous.continuousAt.comp (ContinuousAt.prodMk ?_
          (continuous_const.mul (PiLp.continuous_apply 2 _ 2)).continuousAt)
        have h := (isLocalDiffeomorphAt_pointChart (bI k) (pI k) (q := 0)
          (by simp [mem_chart_source])).contMDiffAt.continuousAt
        exact h.comp_of_eq ((PiLp.continuous_apply 2 _ 0).prodMk
          (PiLp.continuous_apply 2 _ 1)).continuousAt (by simp)
      have hcol : Tendsto (fun w : EuclideanSpace ℝ (Fin 3) =>
          (pointChart (bI k) (pI k) (w 0, w 1),
            Canon.Manifold.halfLineMk ((if false then -1 else 1) * w 2)))
          (𝓝 0) (𝓝 (pI k, 0)) := by
        refine Tendsto.prodMk_nhds ?_ ((Canon.Manifold.continuous_halfLineMk.comp
          (continuous_const.mul (PiLp.continuous_apply 2 _ 2))).tendsto' _ _ (by simp [hu0]))
        have h := (isLocalDiffeomorphAt_pointChart (bI k) (pI k) (q := 0)
          (by simp [mem_chart_source])).contMDiffAt.continuousAt.tendsto.comp hxy
        rwa [pointChart_zero] at h
      filter_upwards [hxy.eventually (hline (pI k) (bI k)), hcol.eventually (hnI k),
        hcont.eventually_mem (hN.mem_nhds (by
          simpa [show pointChart (bI k) (pI k) (0, 0) = pI k from pointChart_zero _ _]
            using hxI k))] with w hq hqn hwN
      rintro ⟨x, hx, hxe⟩
      have heq := hDinj (hGO hx) hwN hxe
      have hu := hsIr _ _ ⟨x, heq⟩
      rw [← hjI _ _ hu] at heq
      have h0 := hq (hqn (hji heq ▸ hx))
      exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0, by simpa [top] using hu⟩
    · have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 3) =>
          sO (pointChart (bO k) (pO k) (w 0, w 1), (if true then -1 else 1) * w 2)) 0 := by
        refine hsO.contMDiff.continuous.continuousAt.comp (ContinuousAt.prodMk ?_
          (continuous_const.mul (PiLp.continuous_apply 2 _ 2)).continuousAt)
        have h := (isLocalDiffeomorphAt_pointChart (bO k) (pO k) (q := 0)
          (by simp [mem_chart_source])).contMDiffAt.continuousAt
        exact h.comp_of_eq ((PiLp.continuous_apply 2 _ 0).prodMk
          (PiLp.continuous_apply 2 _ 1)).continuousAt (by simp)
      have hcol : Tendsto (fun w : EuclideanSpace ℝ (Fin 3) =>
          (pointChart (bO k) (pO k) (w 0, w 1),
            Canon.Manifold.halfLineMk ((if true then -1 else 1) * w 2)))
          (𝓝 0) (𝓝 (pO k, 0)) := by
        refine Tendsto.prodMk_nhds ?_ ((Canon.Manifold.continuous_halfLineMk.comp
          (continuous_const.mul (PiLp.continuous_apply 2 _ 2))).tendsto' _ _ (by simp [hu0]))
        have h := (isLocalDiffeomorphAt_pointChart (bO k) (pO k) (q := 0)
          (by simp [mem_chart_source])).contMDiffAt.continuousAt.tendsto.comp hxy
        rwa [pointChart_zero] at h
      filter_upwards [hxy.eventually (hline (pO k) (bO k)), hcol.eventually (hnO k),
        hcont.eventually_mem (hN.mem_nhds (by
          simpa [show pointChart (bO k) (pO k) (0, 0) = pO k from pointChart_zero _ _]
            using hxO k))] with w hq hqn hwN
      rintro ⟨x, hx, hxe⟩
      have heq := hDinj (hGO hx) hwN hxe
      have hu := hsOr _ _ ⟨x, heq⟩
      rw [← hjO _ _ hu] at heq
      have h0 := hq (hqn (hji heq ▸ hx))
      exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0, by simpa [top] using hu⟩
  obtain ⟨Ψ, a, c, U, δ, lam, hΨ, hΨi, hΨo, hup, hai, ham, hc, hU, h0U, hδ, hlam, hlδ, hprod,
      hcube⟩ := exists_facePositioning hγ hf
    (fun i q hq => by
      have hd : HasFDerivAt (Θ ∘ sq i) (fderiv ℝ (Θ ∘ sq i) q) q :=
        (mdifferentiableAt_iff_differentiableAt.1 (((hΘ.contMDiffAt (hOo.mem_nhds
          (hGO (hsqA i q hq)))).mdifferentiableAt (by simp)).comp q
            ((hsq i q).mdifferentiableAt (by simp)))).hasFDerivAt
      have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ × ℝ) 1) q := by
        rw [← RibbonSkein.OtherBridge.unitSquare_eq]
        exact RibbonSkein.OtherBridge.uniqueDiffOn_unitSquare q
          (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq)
      rw [hu.eq ((hf i).differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt
        (hd.hasFDerivWithinAt.congr (hfe i) (hfe i hq))]
      have hmO := hGO (hsqA i q hq)
      rw [← mfderiv_eq_fderiv, mfderiv_comp q ((hΘ.contMDiffAt (hOo.mem_nhds hmO)).mdifferentiableAt
        (by simp)) ((hsq i q).mdifferentiableAt (by simp)),
        mfderiv_comp (sq i q) ((hD.contMDiffAt (hN.mem_nhds hmO)).mdifferentiableAt (by simp))
        (hj.mdifferentiableAt (by simp))]
      exact ((hD' _ hmO).injective.comp (hjb _).injective).comp (himm i q hq))
    (fun x hx y hy h => by
      refine hinj hx hy (hΘi (hGO (hsqA x.1 x.2 hx)) (hGO (hsqA y.1 y.2 hy)) ?_)
      exact (hfe x.1 hx).symm.trans (h.trans (hfe y.1 hy)))
    (e := e) (Sum.rec hbI hbO) (Sum.rec hbI' hbO')
    (by
      rintro (k | k) (k' | k') h <;> simp only [he0I, he0O] at h
      · exact congrArg Sum.inl (hpI (congrArg Prod.fst
          (B.isOpenEmbedding_inCollar.injective (hΘi (hGO (hPI k)) (hGO (hPI k')) h))))
      · exact absurd ⟨_, rfl⟩ (disjoint_left.1 B.disjoint_collars
          ⟨_, hΘi (hGO (hPI k)) (hGO (hQO k')) h⟩)
      · exact absurd ⟨_, rfl⟩ (disjoint_left.1 B.disjoint_collars
          ⟨_, (hΘi (hGO (hQO k)) (hGO (hPI k')) h).symm⟩)
      · exact congrArg Sum.inr (hpO (congrArg Prod.fst
          (B.isOpenEmbedding_outCollar.injective (hΘi (hGO (hQO k)) (hGO (hQO k')) h)))))
    (by
      rintro (k | k) i ⟨q, hq, h⟩ <;> rw [hfe i hq] at h
      · rw [he0I] at h
        exact hcI k i q hq (hΘi (hGO (hsqA i q hq)) (hGO (hPI k)) h)
      · rw [he0O] at h
        exact hcO k i q hq (hΘi (hGO (hsqA i q hq)) (hGO (hQO k)) h))
    hG
  -- the products at the points
  have hproduct : ∀ (Z : Canon.ClosedOrientedManifold 2) (σ : Z.carrier × ℝ → D.carrier),
      Continuous σ → ∀ (b : Bool) (x : Z.carrier) (a₀ : ℝ × ℝ), σ (x, 0) ∈ N →
      ∃ (g : ℝ × ℝ → Z.carrier) (V : Set (ℝ × ℝ)) (d : ℝ), IsOpen V ∧ a₀ ∈ V ∧ 0 < d ∧ d ≤ δ ∧
        g a₀ = x ∧ MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a₀ ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a₀) ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g V ∧
        InjOn g V ∧ ∀ p ∈ V, ∃ q ∈ U, g p = pointChart b x q ∧ p = a₀ + c • q ∧
          ∀ u ∈ Ico (0 : ℝ) d, σ (g p, u) ∈ N := by
    intro Z σ hσ b x a₀ hxN
    set φ := chartAt (EuclideanSpace ℝ (Fin 2)) x
    set V₀ : Set (ℝ × ℝ) := {q | φ x + planeCoords b q ∈ φ.target}
    have hV₀ : IsOpen V₀ := φ.open_target.preimage
      (continuous_const.add (planeCoords b).continuous)
    have h0V₀ : (0 : ℝ × ℝ) ∈ V₀ := by simp [V₀, φ, mem_chart_source]
    have hld : ∀ q ∈ V₀, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (pointChart b x) q :=
      fun q hq => isLocalDiffeomorphAt_pointChart b x hq
    have hev : ∀ᶠ z in 𝓝 ((0 : ℝ × ℝ), (0 : ℝ)), σ (pointChart b x z.1, z.2) ∈ N := by
      refine (hσ.continuousAt.comp ((ContinuousAt.comp (x := ((0 : ℝ × ℝ), (0 : ℝ)))
        (g := pointChart b x) (hld 0 h0V₀).contMDiffAt.continuousAt continuousAt_fst).prodMk
          continuousAt_snd)).eventually_mem (hN.mem_nhds ?_)
      simpa [pointChart_zero] using hxN
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    set L : ℝ × ℝ → ℝ × ℝ := fun p => c⁻¹ • (p - a₀)
    have hL : ContDiff ℝ ∞ L := (contDiff_id.sub contDiff_const).const_smul _
    set V : Set (ℝ × ℝ) := L ⁻¹' (U ∩ V₀ ∩ ball 0 r)
    have hL0 : L a₀ = 0 := by simp [L]
    have hLd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ L a₀ :=
      ⟨{ toFun := L
         invFun := fun q => a₀ + c • q
         source := univ
         target := univ
         map_source' := fun _ _ => trivial
         map_target' := fun _ _ => trivial
         left_inv' := fun p _ => by simp [L, smul_smul, mul_inv_cancel₀ hc.ne']
         right_inv' := fun q _ => by simp [L, smul_smul, inv_mul_cancel₀ hc.ne']
         open_source := isOpen_univ
         open_target := isOpen_univ
         contMDiffOn_toFun := hL.contMDiff.contMDiffOn
         contMDiffOn_invFun :=
           (contDiff_const.add (contDiff_id.const_smul c)).contMDiff.contMDiffOn },
        trivial, fun _ _ => rfl⟩
    have hgd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (pointChart b x ∘ L) a₀ :=
      hLd.comp _ _ (by rw [hL0]; exact hld 0 h0V₀)
    refine ⟨pointChart b x ∘ L, V, min δ r,
      ((hU.inter hV₀).inter isOpen_ball).preimage hL.continuous,
      by simp [V, hL0, h0U, h0V₀, hr], lt_min hδ hr, min_le_left _ _,
      by simp [hL0, pointChart_zero],
      hgd.mdifferentiableAt (by simp), (hgd.mfderivToContinuousLinearEquiv (by simp)).bijective,
      fun p hp => ((hld _ hp.1.2).contMDiffAt.comp p hL.contMDiff.contMDiffAt).contMDiffWithinAt,
      fun p hp p' hp' h => ?_, fun p hp => ⟨L p, hp.1.1, rfl, ?_, fun u hu => hball (L p, u) ?_⟩⟩
    · have h' := congrArg φ h
      simp only [comp_apply, pointChart, φ, OpenPartialHomeomorph.right_inv _ hp.1.2,
        OpenPartialHomeomorph.right_inv _ hp'.1.2, add_right_inj] at h'
      exact sub_left_injective (smul_right_injective _ (inv_ne_zero hc.ne')
        ((planeCoords b).injective h'))
    · simp [L, smul_smul, mul_inv_cancel₀ hc.ne']
    · rw [Prod.mk_zero_zero, mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      refine ⟨mem_ball_zero_iff.1 hp.2, ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hu.1]
      exact hu.2.trans_le (min_le_right _ _)
  have hlamd : ∀ d ≤ δ, lam * d < 1 := fun d hd =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd hlam.le) hlδ
  refine ⟨{
    map := Ψ ∘ Θ
    dom := O
    isOpen_dom := hOo
    image_subset := hGO
    contMDiffOn := hΨ.contMDiff.comp_contMDiffOn hΘ
    injOn := fun x hx y hy h => hΘi hx hy (hΨi h)
    bijective := fun x hx => ?_
    preserves := fun x hx hxi => PreservesOrientationAt.comp (hΨo _)
      (PreservesOrientationAt.comp (hDpos _ hx) (hjo x hxi)
        ((hD.contMDiffAt (hN.mem_nhds hx)).mdifferentiableAt (by simp))
        (hj.mdifferentiableAt (by simp)))
      (hΨ.differentiable (by simp) _).mdifferentiableAt
      ((hΘ.contMDiffAt (hOo.mem_nhds hx)).mdifferentiableAt (by simp))
    upward := fun i q hq => ?_
    mem_openCube := fun x hx hxi => ?_
    bottom := fun k => a (Sum.inl k)
    top := fun k => a (Sum.inr k)
    bottom_injective := hai.comp Sum.inl_injective
    top_injective := hai.comp Sum.inr_injective
    bottom_mem := fun k => ham _
    top_mem := fun k => ham _
    scale := lam
    scale_pos := hlam
    bottom_product := fun k => ?_
    top_product := fun k => ?_ }⟩
  · have h1 : mfderiv (collarModel 2) (𝓡 3) (Ψ ∘ Θ) x =
        (mfderiv (𝓡 3) (𝓡 3) Ψ (Θ x)).comp (mfderiv (collarModel 2) (𝓡 3) Θ x) :=
      mfderiv_comp x (hΨ.differentiable (by simp) _).mdifferentiableAt
        ((hΘ.contMDiffAt (hOo.mem_nhds hx)).mdifferentiableAt (by simp))
    rw [h1, mfderiv_comp x ((hD.contMDiffAt (hN.mem_nhds hx)).mdifferentiableAt (by simp))
      (hj.mdifferentiableAt (by simp))]
    exact (hΨo _).bijective.comp ((hD' _ hx).comp (hjb x))
  · have hmO : sq i q ∈ O := hGO (hsqA i q hq)
    have hd : HasFDerivAt ((Ψ ∘ Θ) ∘ sq i) (fderiv ℝ ((Ψ ∘ Θ) ∘ sq i) q) q :=
      (mdifferentiableAt_iff_differentiableAt.1 (((hΨ.contMDiff.comp_contMDiffOn hΘ).contMDiffAt
        (hOo.mem_nhds hmO)).mdifferentiableAt (by simp) |>.comp q
          ((hsq i q).mdifferentiableAt (by simp)))).hasFDerivAt
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ × ℝ) 1) q := by
      rw [← RibbonSkein.OtherBridge.unitSquare_eq]
      exact RibbonSkein.OtherBridge.uniqueDiffOn_unitSquare q
        (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq)
    rw [hu.eq hd.hasFDerivWithinAt (((hΨ.comp (hf i)).differentiable (by simp) q).hasFDerivAt
      |>.hasFDerivWithinAt.congr (fun p hp => (congrArg Ψ (hfe i hp)).symm)
        (congrArg Ψ (hfe i hq)).symm)]
    exact hup i q hq
  · refine hcube _ (hcov ▸ mem_image_of_mem Θ hx) fun k h => ?_
    have hni := ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hxi
    rcases k with k | k
    · rw [he0I] at h
      exact hni (hΘi (hGO hx) (hGO (hPI k)) h ▸ B.inFace_mem_boundary _)
    · rw [he0O] at h
      exact hni (hΘi (hGO hx) (hGO (hQO k)) h ▸ B.outFace_mem_boundary _)
  · obtain ⟨g, V, d, hV, hVa, hd, hdδ, hg, hgm, hgb, hgs, hgi, hgp⟩ :=
      hproduct X sI hsI.contMDiff.continuous (bI k) (pI k) (a (Sum.inl k)) (hxI k)
    refine ⟨g, V, d, hV, hVa, hd, hlamd d hdδ, hg, hgm, hgb, hgs, hgi, fun p hp u hu => ?_⟩
    obtain ⟨q, hq, hgq, hpq, hN'⟩ := hgp p hp
    have hj' := hjI (g p) u hu.1
    refine ⟨show j _ ∈ N by rw [hj']; exact hN' u hu, ?_⟩
    have h := hprod (Sum.inl k) q hq u ⟨hu.1, hu.2.trans_le hdδ⟩
    show Knot.coords3 (Ψ (D₀ (j _))) = _
    rw [hj', hgq, hpq]
    simpa [e, top] using h
  · obtain ⟨g, V, d, hV, hVa, hd, hdδ, hg, hgm, hgb, hgs, hgi, hgp⟩ :=
      hproduct Y sO hsO.contMDiff.continuous (bO k) (pO k) (a (Sum.inr k)) (hxO k)
    refine ⟨g, V, d, hV, hVa, hd, hlamd d hdδ, hg, hgm, hgb, hgs, hgi, fun p hp u hu => ?_⟩
    obtain ⟨q, hq, hgq, hpq, hN'⟩ := hgp p hp
    have hj' := hjO (g p) u hu.1
    refine ⟨show j _ ∈ N by rw [hj']; exact hN' u hu, ?_⟩
    have h := hprod (Sum.inr k) q hq u ⟨hu.1, hu.2.trans_le hdδ⟩
    show Knot.coords3 (Ψ (D₀ (j _))) = _
    rw [hj', hgq, hpq]
    simpa [e, top] using h

end DefectTQFT.GraphDrawing

end
