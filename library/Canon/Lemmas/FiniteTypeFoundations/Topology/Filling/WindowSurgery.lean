/-
Reglued windows of a presentation are surgeries along claspers.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Puncture
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Window

/-!
# Surgery in a window of a presentation

A chart of the window into the cube which keeps the orientation, and in which the tubes of a
presentation stay in small tubes around the lines, makes a piece of the presented cobordism out of
the window off the lines.  A clasper there whose surgery is carried out by a regluing of the cube
changes the cobordism into one presented by the moved tubes: a surgery of the degree of the
clasper when it is connected and allowable, along a Y-graph when it is one.

## Main results

* `FiniteTypeFoundations.exists_windowPiece`.
-/

open Set Metric Topology TopManifold Clasper
open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations

open FiniteTypeFoundations.LocalDegree

/-- A surgery depends only on the open solid tori. -/
theorem IsSurgeryRelBoundary.congr {ι X M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {κ κ' : ι → ℝ × ℂ → M} {m : X → M} {m' : X → M'} (h : IsSurgeryRelBoundary κ m m')
    (e : ∀ x, EqOn (κ' x) (κ x) (univ ×ˢ ball (0 : ℂ) 1)) : IsSurgeryRelBoundary κ' m m' := by
  obtain ⟨⟨hc, hi⟩, hoff, φ, ν, ⟨h1, h2, h3, h4, h5⟩, hp⟩ := h
  have hcore : GraphClasper.tubeCores κ' = GraphClasper.tubeCores κ := by
    simp only [GraphClasper.tubeCores]
    exact iUnion_congr fun x => congrArg range
      (funext fun t => e x ⟨trivial, mem_ball_self one_pos⟩)
  refine ⟨⟨fun x => ⟨(hc x).1.congr (e x), ?_⟩, fun x x' q hq q' hq' => ?_⟩,
    hcore ▸ hoff, φ, ν,
    ⟨hcore ▸ h1, h2, hcore ▸ h3, hcore ▸ h4, fun x t θ r hr => ?_⟩, hp⟩
  · rw [show ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict (κ' x) =
      ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict (κ x) from funext fun q => e x q.2]
    exact (hc x).2
  · rw [e x hq, e x' hq']
    exact hi x x' q hq q' hq'
  · rw [e x ⟨trivial, mem_ball_zero_iff.2 (by
      simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1] using hr.2)⟩]
    exact h5 x t θ r hr

variable {g f k m : ℕ} {S : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space} {B : BottomTopTangle g f} {M : Cobordism g f}

/-- **A window of a presentation carries surgeries along claspers.**  The chart keeps the
orientation at one point away from the lines, from which the side of the cube is reached without
meeting a tube. -/
theorem exists_windowPiece (hT : AreTubesOf S K J) (hB : IsFilledBy K J B) (hM : B.Presents M)
    {χ : Space → Space} (hχc : ContinuousOn χ (window m)) (hχi : InjOn χ (window m))
    (hχm : MapsTo χ (window m) openCube) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hR : R ≤ 1 / 2)
    (hclear : ∀ x ∈ window m, χ x ∈ tubeSet K J → x ∈ lineTubes m ρ)
    {x₀ : Space} (hx₀ : x₀ ∈ window m) (hx₀R : ∀ p : Fin m, R < ‖lineCoord p x₀‖)
    (hχo : Carries spaceClass spaceClass χ x₀)
    (hside : ∀ y ∈ Icc (χ x₀ 1) 1, !₂[χ x₀ 0, y, χ x₀ 2] ∉ tubeSet K J)
    (G : GraphClasper ((Manifold.Orientation.euclidean 3).restrictOpens (punctured m))
      (∅ : Set (punctured m))) {U : Set (punctured m)}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → punctured m}
    (hU : G.IsSurgeryTube U κ)
    (hfar : ∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, ∀ p : Fin m,
      R ≤ ‖lineCoord p (κ i q : Space)‖)
    {τ : Fin G.numEdges × Bool → ℝ × ℂ → Space} {F : Space → Space}
    {S' : FramedTangleB (g + f) k} {K' : ArcIndex g f → ℝ × ℂ → Space}
    {J' : Fin k → ℝ × ℂ → Space} {B' : BottomTopTangle g f}
    (hreg : IsTopologicalRegluing (fun i q => χ (κ i q : Space)) F τ)
    (hfix : ∀ q ∉ openCube, F q = q) (hτ : ∀ i, MapsTo (τ i) (univ ×ˢ ball 0 1) openCube)
    (hT' : AreTubesOf S' K' J') (hB' : IsFilledBy K' J' B')
    (hKF : ∀ a t w, t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 2 → K' a (t, w) = F (K a (t, w)))
    (hJF : ∀ j t w, ‖w‖ ≤ 2 → J' j (t, w) = F (J j (t, w))) :
    ∃ N : Cobordism g f, B'.Presents N ∧
      (IsConnected G.carrier → G.IsAllowable → M.IsYkSurgery G.numNodes N) ∧
      (G.IsYGraph → M.IsYGraphSurgery N) := by
  obtain ⟨e, he, heI, ⟨ε, hε, hpos⟩, hsurg⟩ := hB.exists_surgery_of_regluing hT hM
  obtain ⟨s, hsc, hsi, hsm, hsfix⟩ := exists_windowSqueeze hρ hρR hR
  have hchart : ∀ w : punctured m, ∃ ψ : OpenPartialHomeomorph (punctured m) Space, w ∈ ψ.source :=
    fun w => by
      have : Nonempty (punctured m : Set Space) := ⟨w⟩
      exact ⟨(punctured m).2.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩
  let D := openCube \ tubeSet K J
  have hmap : ∀ x ∈ (punctured m), χ (s x) ∈ D := fun x hx =>
    ⟨hχm (hsm hx).1, fun hm => (hsm hx).2 (hclear _ (hsm hx).1 hm)⟩
  -- the window in the cobordism
  have hψc : ContinuousOn (fun x => e (χ (s x))) (punctured m) :=
    (continuousOn_iff_continuous_domRestrict.2 he.continuous).comp
      (hχc.comp hsc fun x hx => (hsm hx).1) hmap
  have hψi : InjOn (fun x => e (χ (s x))) (punctured m) := fun x hx y hy h =>
    hsi hx hy (hχi (hsm hx).1 (hsm hy).1 (injOn_iff_injective.2 he.injective
      (hmap x hx) (hmap y hy) h))
  obtain ⟨hemb, hint⟩ := isOpenEmbedding_interior_of_injective M.isTopologicalManifold
    (X := (punctured m)) hchart hψc.domRestrict hψi.injective
  -- its orientation
  have hx₀p : x₀ ∈ (punctured m) := mem_punctured.2 ⟨hx₀, fun p h => by
    have := hx₀R p
    rw [h, norm_zero] at this
    linarith⟩
  have hsx₀ : ∀ᶠ x in 𝓝 x₀, s x = x := by
    filter_upwards [Filter.eventually_all.2 fun p : Fin m =>
      (continuous_lineCoord p).norm.continuousAt.eventually (lt_mem_nhds (hx₀R p))] with x hx
    exact hsfix x fun p => (hx p).le
  have hM' := M.isTopologicalManifold
  have := hM'.t2Space
  have := regularSpace_of_manifold hM'
  have hcar : ∀ x ∈ (punctured m),
      Carries spaceClass (localClass M.orientation) (fun x => e (χ (s x))) x := by
    have h1 : χ x₀ ∈ D := hsx₀.self_of_nhds ▸ hmap x₀ hx₀p
    obtain ⟨hq0, hq1, hq2⟩ := h1.1
    let P₁ : Space := !₂[χ x₀ 0, max (χ x₀ 1) (1 - ε / 2), χ x₀ 2]
    have hP₁ : P₁ ∈ openCube := by
      refine ⟨by simpa [P₁] using hq0, ?_, by simpa [P₁] using hq2⟩
      have hh := max_lt (abs_lt.1 hq1).2 (by linarith : 1 - ε / 2 < 1)
      exact abs_lt.2 ⟨by simp [P₁]; exact Or.inl (abs_lt.1 hq1).1, by simpa [P₁] using hh⟩
    have hseg : segment ℝ (χ x₀) P₁ ⊆ (tubeSet K J)ᶜ := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      obtain rfl : a = 1 - b := by linarith
      have he' : (1 - b) • χ x₀ + b • P₁ =
          !₂[χ x₀ 0, χ x₀ 1 + b * (max (χ x₀ 1) (1 - ε / 2) - χ x₀ 1), χ x₀ 2] := by
        ext i
        fin_cases i <;> simp [P₁] <;> ring
      rw [he']
      have h2 : max (χ x₀ 1) (1 - ε / 2) ≤ 1 := max_le (abs_lt.1 hq1).2.le (by linarith)
      exact hside _ ⟨by nlinarith [le_max_left (χ x₀ 1) (1 - ε / 2)],
        by nlinarith [le_max_left (χ x₀ 1) (1 - ε / 2)]⟩
    have hcpt : IsCompact (segment ℝ (χ x₀) P₁) :=
      segment_eq_image_lineMap ℝ (χ x₀) P₁ ▸ isCompact_Icc.image AffineMap.lineMap_continuous
    obtain ⟨r, hr, hrT⟩ := hcpt.exists_thickening_subset_open
      hT.isCompact_tubeSet.isClosed.isOpen_compl hseg
    let V := thickening r (segment ℝ (χ x₀) P₁) ∩ openCube
    have hcube : openCube = interior standardCube := interior_standardCube.symm
    have hVo : IsOpen V := isOpen_thickening.inter (hcube ▸ isOpen_interior)
    have hVc : IsPreconnected V :=
      (((convex_segment _ _).thickening r).inter
        (hcube ▸ convex_standardCube.interior)).isPreconnected
    have hχV : χ x₀ ∈ V :=
      ⟨self_subset_thickening hr _ (left_mem_segment ℝ _ _), h1.1⟩
    have hec : Carries spaceClass (localClass M.orientation) e (χ x₀) :=
      hpos V hVo hVc (fun q hq => ⟨hq.2, hrT hq.1⟩) ⟨P₁,
        ⟨self_subset_thickening hr _ (right_mem_segment ℝ _ _), hP₁⟩,
        by simp [P₁]; exact Or.inr (by linarith)⟩ _ hχV
    have h0 : Carries spaceClass (localClass M.orientation) (fun x => e (χ (s x))) x₀ :=
      (hχo.comp hec).congr (hsx₀.mono fun x hx => congrArg (fun y => e (χ y)) hx.symm)
    exact fun x hx => LocalDegree.carries_of_carries
      (isFamilyOn_spaceClass.mono (punctured m).2 (subset_univ _))
      (isFamilyOn_localClass M.orientation hM') isPreconnected_punctured hemb
      (fun y hy => hint ⟨y, hy⟩) hx₀p h0 hx
  have hb := isOrientedPiece_of_carries M hemb (fun x hx => hint ⟨x, hx⟩) hcar
  -- the surgery
  have hjc : ContinuousOn χ (punctured m) := hχc.mono fun x hx => (mem_punctured.1 hx).1
  have hji : InjOn χ (punctured m) := hχi.mono fun x hx => (mem_punctured.1 hx).1
  have hjo : IsOpenEmbedding ((punctured m : Set Space).domRestrict χ) :=
    .of_continuous_injective_isOpenMap hjc.domRestrict hji.injective fun V hV => by
      obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
      rw [image_domRestrict]
      exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hO.inter (punctured m).2)
        (hjc.mono inter_subset_right) (hji.mono inter_subset_right)
  have hκ : IsOpenSolidTori fun i q => χ (κ i q : Space) :=
    isOpenSolidTori_comp_of_isFramedTubes hU.isFramedTubes hjo
  obtain ⟨N, hN, hP⟩ := hsurg hκ hreg hfix (fun i q hq => by
    rw [← hsfix _ (hfar i q hq)]
    exact hmap _ (κ i q).2) hτ hT' hB' hKF hJF
  let P : M.InteriorPiece :=
    ⟨⟨punctured m, (Manifold.Orientation.euclidean 3).restrictOpens (punctured m)⟩, _, hb⟩
  have hsur : M.IsSurgeryAlong P κ N :=
    hN.congr fun i q hq => congrArg (fun x => e (χ x)) (hsfix _ (hfar i q hq))
  exact ⟨N, hP, fun hc ha => ⟨P, G, hc, ha, rfl, U, κ, hU, hsur⟩,
    fun hY => ⟨P, G, hY, U, κ, hU, hsur⟩⟩

end FiniteTypeFoundations

end
