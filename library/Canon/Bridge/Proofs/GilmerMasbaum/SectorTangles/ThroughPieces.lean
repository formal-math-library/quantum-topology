/-
The cylinder in the middle of two gluings: its charts and the places of the pieces.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SeamStrips
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.CylinderPictures
import Canon.Bridge.Proofs.Bordism.CopyOrientation
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.RelationPreimage

/-!
# A bordism in the middle of two gluings

Positive coordinates of space inside a middle bordism become positive coordinates of the glued
manifold, and an inner point of one of the three parts is in neither of the others.  The strip
round a banded point of the cylinder is immersed off its edges and reads the collars near them,
and the strips across a seam are immersed at the seam.

## Main results

* `GilmerMasbaum.isPositiveEmbedding_through`, `GilmerMasbaum.middle_not_mem`;
* `GilmerMasbaum.exists_pictureChart_collar`, `GilmerMasbaum.pictureChart_immersed`;
* `GilmerMasbaum.seamStrip_immersed`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology
open BordismB Manifold

namespace GilmerMasbaum

open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.LineKink (Space)
open Canon.Skein.BoxAlgebra (pieceVel pieceWidth)

/-- The composite of two immersions is one. -/
theorem injective_mfderiv_comp {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {I'' : ModelWithCorners ℝ E'' H''} {M M' M'' : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] [TopologicalSpace M'']
    [ChartedSpace H'' M''] {g : M' → M''} {f : M → M'} {x : M}
    (hg : MDifferentiableAt I' I'' g (f x)) (hf : MDifferentiableAt I I' f x)
    (hgi : Injective (mfderiv I' I'' g (f x))) (hfi : Injective (mfderiv I I' f x)) :
    Injective (mfderiv I I'' (g ∘ f) x) := by
  rw [mfderiv_comp x hg hf]
  exact hgi.comp hfi

section Middle

variable {M N R Q : ClosedOrientedManifold 2} {W₁ : BordismB M N} {W₂ : BordismB N R}
  {W₃ : BordismB R Q} {WZ : BordismB M R} {j₁ : W₁.carrier → WZ.carrier}
  {j₂ : W₂.carrier → WZ.carrier} {X : BordismB M Q} {g₁ : WZ.carrier → X.carrier}
  {g₂ : W₃.carrier → X.carrier}

/-- An inner point of the middle is in neither of the other parts, and the outer parts are
apart. -/
theorem middle_not_mem (h : IsGluing W₁ W₂ WZ j₁ j₂) (h' : IsGluing WZ W₃ X g₁ g₂) :
    (∀ u v, g₁ (j₁ u) ≠ g₂ v) ∧
      (∀ w u, g₁ (j₁ u) = g₁ (j₂ w) → ¬(𝓡∂ (2 + 1)).IsInteriorPoint w ∧
        ¬(𝓡∂ (2 + 1)).IsInteriorPoint u) ∧
      ∀ w v, g₁ (j₂ w) = g₂ v → ¬(𝓡∂ (2 + 1)).IsInteriorPoint w ∧
        ¬(𝓡∂ (2 + 1)).IsInteriorPoint v := by
  have hmem : ∀ z, z ∈ WZ.outCollar '' {p | p.1.1 0 = 0} ↔
      ∃ y, z = WZ.outCollar (halfLineMk 0, y) :=
    fun z => BordismB.mem_image_collar_zero_iff _ z
  refine ⟨fun u v he => ?_, fun w u he => ?_, fun w v he => ?_⟩
  · obtain ⟨y, hy, -⟩ := (h'.eq_iff _ _).1 he
    exact h.left_not_mem_outSeam u ((hmem _).2 ⟨y, hy⟩)
  · obtain ⟨y, hu, hw⟩ := (h.eq_iff _ _).1 (h'.injective_left he)
    rw [(𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint,
      (𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint, not_not, not_not]
    refine ⟨?_, ?_⟩
    · show w ∈ (𝓡∂ (2 + 1)).boundary W₂.carrier
      rw [W₂.boundary_eq, hw]
      exact Or.inl ⟨_, by simp [halfLineMk], rfl⟩
    · show u ∈ (𝓡∂ (2 + 1)).boundary W₁.carrier
      rw [W₁.boundary_eq, hu]
      exact Or.inr ⟨_, by simp [halfLineMk], rfl⟩
  · obtain ⟨y, hy, hv⟩ := (h'.eq_iff _ _).1 he
    rw [(𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint,
      (𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint, not_not, not_not]
    refine ⟨?_, ?_⟩
    · show w ∈ (𝓡∂ (2 + 1)).boundary W₂.carrier
      rw [W₂.boundary_eq]
      exact Or.inr ((h.right_mem_outSeam_iff w).1 ((hmem _).2 ⟨y, hy⟩))
    · show v ∈ (𝓡∂ (2 + 1)).boundary W₃.carrier
      rw [W₃.boundary_eq, hv]
      exact Or.inl ⟨_, by simp [halfLineMk], rfl⟩

/-- **Coordinates of the middle in the glued manifold.** -/
theorem isPositiveEmbedding_through (h : IsGluing W₁ W₂ WZ j₁ j₂)
    (h' : IsGluing WZ W₃ X g₁ g₂) {φ : Space → W₂.carrier}
    (hφ : IsPositiveEmbedding (I := Canon.collarModel 2) W₂.toOther.orientation
      (W₂.toOtherDiffeomorph ∘ φ))
    (hint : ∀ p, (𝓡∂ (2 + 1)).IsInteriorPoint (φ p)) :
    IsPositiveEmbedding (I := 𝓡∂ (2 + 1)) X.orientation.toOther (g₁ ∘ j₂ ∘ φ) ∧
      IsPositiveEmbedding (I := Canon.collarModel 2) X.toOther.orientation
        (X.toOtherDiffeomorph ∘ (g₁ ∘ j₂ ∘ φ)) := by
  have hsm : ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) ∞ φ := by
    have := W₂.toOtherDiffeomorph.symm.contMDiff.comp hφ.2.1
    refine this.congr fun p => ?_
    exact (W₂.toOtherDiffeomorph.symm_apply_apply (φ p)).symm
  have hpos := hφ.of_comp hsm W₂.toOtherDiffeomorph.contMDiff W₂.toOtherDiffeomorph.injective
    W₂.isOrientationPreserving_toOtherDiffeomorph
  have hbd : ∀ p, φ p ∉ (𝓡∂ (2 + 1)).boundary W₂.carrier := fun p =>
    ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint p)
  have h₂ : ∀ p, φ p ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun p hm =>
    hbd p (by rw [W₂.boundary_eq]; exact Or.inl hm)
  have h₁ : ∀ p, j₂ (φ p) ∉ WZ.outCollar '' {p | p.1.1 0 = 0} := fun p hm =>
    hbd p (by rw [W₂.boundary_eq]; exact Or.inr ((h.right_mem_outSeam_iff _).1 hm))
  have hX := (hpos.comp_at (o' := WZ.orientation.toOther) h.injective_right
      (fun p => (h.2.2.2.2.1 _ (h₂ p)).1) fun p =>
    (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 (h.2.2.2.2.1 _ (h₂ p)).2).comp_at
      (o' := X.orientation.toOther) h'.injective_left (fun p => (h'.2.2.2.1 _ (h₁ p)).1) fun p =>
        (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 (h'.2.2.2.1 _ (h₁ p)).2
  exact ⟨hX, hX.comp_at X.toOtherDiffeomorph.injective
    (fun p => X.toOtherDiffeomorph.isLocalDiffeomorph _)
    fun p => X.isOrientationPreserving_toOtherDiffeomorph _⟩

end Middle

/-- The strips across a seam are smooth and immersed at the seam. -/
theorem seamStrip_immersed {M N R : ClosedOrientedManifold 2} {W₁ : BordismB M N}
    {W₂ : BordismB N R} {X : BordismB M R} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) {η : ℝ → N.carrier}
    (hη : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ η (Icc (-1) 1))
    (hη' : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) η (Icc (-1) 1) t ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (_root_.Skein.seamStrip (bicollar W₁ W₂ j₁ j₂) η κ) (0, 0) ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
        (_root_.Skein.seamStrip (bicollar W₁ W₂ j₁ j₂) η κ) (0, 0)) := by
  have hn : (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((0, 0) : ℝ × ℝ) :=
    prod_mem_nhds Filter.univ_mem (Icc_mem_nhds (by norm_num) (by norm_num))
  have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (_root_.Skein.seamStrip (bicollar W₁ W₂ j₁ j₂) η κ) (0, 0) := by
    refine ContMDiffOn.contMDiffAt ?_ hn
    exact h.contMDiff_bicollar.comp_contMDiffOn ((contDiff_const.mul contDiff_fst).contMDiff
      |>.contMDiffOn.prodMk (hη.comp (contDiff_snd (E := ℝ) (F := ℝ)
        (n := ∞)).contMDiff.contMDiffOn fun q hq => hq.2))
  have hq : ((0, 0) : ℝ × ℝ) ∈ _root_.Skein.bandRect :=
    ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
  have hu := (_root_.Skein.uniqueDiffOn_bandRect _ hq).uniqueMDiffWithinAt
  have hP := (W₂.isCollarMap_inCollar.contMDiffOn_productEnd hη hκ.le _
    hq).mdifferentiableWithinAt (by simp)
  refine ⟨hsm, ?_⟩
  have he : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
      (_root_.Skein.seamStrip (bicollar W₁ W₂ j₁ j₂) η κ) _root_.Skein.bandRect (0, 0) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
          (_root_.Skein.seamStrip (bicollar W₁ W₂ j₁ j₂) η κ) (0, 0) :=
    mfderivWithin_eq_mfderiv hu (hsm.mdifferentiableAt (by simp))
  rw [← he,
    mfderivWithin_congr (f₁ := _root_.Skein.seamStrip (bicollar W₁ W₂ j₁ j₂) η κ)
      (f := j₂ ∘ _root_.Skein.productEnd W₂.inCollar η κ)
      (fun q hq' => h.bicollar_of_nonneg (mul_nonneg hκ.le hq'.1.1) _)
      (h.bicollar_of_nonneg (by simp) _),
    mfderiv_comp_mfderivWithin _ ((h.contMDiff_right _).mdifferentiableAt (by simp)) hP hu]
  exact (h.injective_mfderiv_right _).comp
    (W₂.isCollarMap_inCollar.injective_mfderivWithin_productEnd hη hη' hκ hq)

section Chart

variable {S : ExtendedSurface} {P : WRT.BandedPoints S}

/-- Off the edges the strip round a point is smooth, immersed and inside the cylinder. -/
theorem pictureChart_immersed {θ : ℝ → ℝ} {κ : ℝ} (hθ : IsPictureLevels θ κ) (i : Fin P.count)
    {p : ℝ × ℝ} (h₁ : p.1 ∈ Ioo (3 / 2 : ℝ) (9 / 2)) (h₂ : p.2 ∈ Ioo (-24 : ℝ) 24) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (pictureChart P θ i) p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (pictureChart P θ i) p) ∧
      (𝓡∂ (2 + 1)).IsInteriorPoint (pictureChart P θ i p) := by
  have hn : pictureWindow ∈ 𝓝 p :=
    prod_mem_nhds (Icc_mem_nhds h₁.1 h₁.2) (Icc_mem_nhds h₂.1 h₂.2)
  refine ⟨(contMDiffOn_pictureChart hθ i).contMDiffAt hn, ?_, ?_⟩
  · have := injective_mfderivWithin_pictureChart (P := P) hθ i (mem_of_mem_nhds hn)
    rwa [mfderivWithin_of_mem_nhds hn] at this
  · refine ((𝓡∂ (2 + 1)).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ?_
    rcases (pictureChart_mem_boundary_iff hθ i (Ioo_subset_Icc_self h₂)).1 hb with e | e
    · exact absurd e h₂.1.ne'
    · exact absurd e h₂.2.ne

/-- Near the edges the strip round a point reads the collars at the speed of the levels. -/
theorem exists_pictureChart_collar {θ : Fin P.count → ℝ → ℝ} {κ : ℝ}
    (hθ : ∀ i, IsPictureLevels (θ i) κ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ i u, ∀ s ∈ Icc (0 : ℝ) δ,
      pictureChart P (θ i) i (u, -24 + s) = (cylinder S.surface).outCollar
          (halfLineMk (κ * s), P.interval i ((u - 3) / (3 / 2))) ∧
      pictureChart P (θ i) i (u, 24 - s) = (cylinder S.surface).inCollar
          (halfLineMk (κ * s), P.interval i ((u - 3) / (3 / 2))) := by
  choose δθ hδθ hedge using fun i => (hθ i).edges
  obtain ⟨δ, hδ, hδ4, hle⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ i, δ ≤ δθ i := by
    obtain ⟨δ, h1, h2⟩ := ((eventually_mem_nhdsWithin).and (((eventually_le_nhds
      (show (0 : ℝ) < 1 / 4 by norm_num)).and (Filter.eventually_all.2 fun i =>
        eventually_le_nhds (hδθ i))).filter_mono nhdsWithin_le_nhds) :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi (0 : ℝ) ∧ (δ ≤ 1 / 4 ∧ ∀ i, δ ≤ δθ i)).exists
    exact ⟨δ, h1, h2⟩
  refine ⟨δ, hδ, hδ4, fun i u s hs => ?_⟩
  obtain ⟨e1, e2⟩ := hedge i s ⟨hs.1, hs.2.trans (hle i)⟩
  have hh : halfLineCoord (halfLineMk (κ * s)) = κ * s :=
    halfLineCoord_mk_of_nonneg (mul_nonneg (hθ i).pos.le hs.1)
  have hs4 : s ≤ 1 / 4 := hs.2.trans hδ4
  have m1 : ((u, -24 + s) : ℝ × ℝ).2 ∈ Icc (-24 : ℝ) 24 :=
    ⟨by simp only; linarith [hs.1], by simp only; linarith⟩
  have m2 : ((u, 24 - s) : ℝ × ℝ).2 ∈ Icc (-24 : ℝ) 24 :=
    ⟨by simp only; linarith, by simp only; linarith [hs.1]⟩
  constructor <;> refine cylinder_ext ?_ ?_
  · rw [(pictureChart_coords (hθ i) i m1).1]
    exact e1.trans ((cylinderOutCollar_fst _).trans (by rw [hh])).symm
  · rw [(pictureChart_coords (hθ i) i m1).2]
    rfl
  · rw [(pictureChart_coords (hθ i) i m2).1]
    exact e2.trans ((cylinderInCollar_fst _).trans (by rw [hh])).symm
  · rw [(pictureChart_coords (hθ i) i m2).2]
    rfl

end Chart

end GilmerMasbaum

end
