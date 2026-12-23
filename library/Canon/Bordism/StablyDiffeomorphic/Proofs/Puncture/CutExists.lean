/-
A closed manifold cut along a band.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.CutBoth
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Bordism.Oriented.TwoClassAssoc
import Canon.Manifold.Orientation.ModelChange

/-!
# A closed manifold cut along a band

A closed oriented manifold with a connected band bounding a closed set is, up to an
orientation-preserving diffeomorphism, a gluing of two bordisms along the middle of the band.

## Main results

* `BordismB.HandleCalculus.exists_cut_of_band`: the cut, with the sides of the points off the band.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace HandleCalculus

variable {m : ℕ}

/-- A connected band preserves orientation or preserves it for the reversed middle. -/
theorem exists_band_orientation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] (o : Manifold.Orientation I X)
    (L : ClosedOrientedManifold m) [PreconnectedSpace L.carrier] {β : ℝ × L.carrier → X}
    (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ β) :
    (∀ p, (Manifold.lineOrientation.prod L.orientation).PreservesAt o β p) ∨
      ∀ p, (Manifold.lineOrientation.prod (-L.orientation)).PreservesAt o β p := by
  rcases isEmpty_or_nonempty L.carrier with hL | ⟨⟨x₀⟩⟩
  · exact Or.inl fun p => isEmptyElim p.2
  set oL : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × L.carrier) :=
    Manifold.lineOrientation.prod L.orientation with hoL
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 m)) I 1 β univ :=
    (hβ.contMDiff.of_le (by simp)).contMDiffOn
  have hbij : ∀ p, Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) I β p) := fun p =>
    ((hβ p).mfderivToContinuousLinearEquiv (by simp)).bijective
  rcases Manifold.Orientation.preservesAt_or_neg oL o (hbij (0, x₀)) with h | h
  · exact Or.inl fun p => Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
      isOpen_univ isPreconnected_univ h1 (fun y _ => hbij y) (mem_univ _) h (mem_univ p)
  · refine Or.inr fun p => ?_
    have hp : oL.PreservesAt (-o) β p :=
      Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
        isOpen_univ isPreconnected_univ h1 (fun y _ => hbij y) (mem_univ _) h (mem_univ p)
    rw [Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.preservesAt_neg_left_iff.2 hp

/-- **A closed manifold is cut along a connected band bounding a closed set.** -/
theorem exists_cut_of_band (Y : ClosedOrientedManifold (m + 1)) (L : ClosedOrientedManifold m)
    [PreconnectedSpace L.carrier] {β : ℝ × L.carrier → Y.carrier}
    (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 (m + 1)) ∞ β) (hβi : Injective β)
    {K : Set Y.carrier} (hK : IsClosed K) (hβK : ∀ p, β p ∈ K ↔ 0 ≤ p.1)
    (hfr : frontier K ⊆ β '' {p | p.1 = 0}) :
    ∃ (b : ClosedOrientedManifold m) (f : BordismB (ClosedOrientedManifold.empty m) b)
      (g : BordismB b (ClosedOrientedManifold.empty m))
      (e₀ : Y.carrier ≃ₘ^∞⟮𝓡 (m + 1), 𝓡∂ (m + 1)⟯ (glue f g).carrier),
      Y.orientation.Preserves (glue f g).orientation e₀ ∧
        (∀ z ∉ K, e₀ z ∉ range (glueR f g)) ∧
        ∀ z ∈ interior K, e₀ z ∉ range (glueL f g) := by
  set d := Manifold.OverHalfSpace.diffeomorph (m + 1) Y.carrier ∞
  set oX := Manifold.OverHalfSpace.orientation (m + 1) Y.orientation
  set W : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m) :=
    ofClosed (Manifold.OverHalfSpace (m + 1) Y.carrier) oX
  have hdo : Y.orientation.Preserves W.orientation d :=
    Manifold.ModelChange.preserves_equiv _ _ _
  have hβd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (fun p => (d (β p) : W.carrier)) := fun p =>
    IsLocalDiffeomorphAt.comp _ _ (hβ p) (d.isLocalDiffeomorph _)
  obtain ⟨L', hL'⟩ : ∃ oL : Manifold.Orientation (𝓡 m) L.carrier,
      ∀ p, (Manifold.lineOrientation.prod oL).PreservesAt W.orientation
        (fun p => (d (β p) : W.carrier)) p := by
    rcases exists_band_orientation W.orientation L hβd with h | h
    exacts [⟨L.orientation, h⟩, ⟨-L.orientation, h⟩]
  let b : ClosedOrientedManifold m := { L with orientation := L' }
  let β' : ℝ × b.carrier → Manifold.OverHalfSpace (m + 1) Y.carrier := fun p => d (β p)
  obtain ⟨h, hhc, hhK, hhβ, hhcov⟩ := exists_continuous_height b β'
    (d '' K) (δ := 1) one_pos (d.toHomeomorph.isClosed_image.2 hK) (fun p _ => hβd p)
    (fun p _ q _ e => hβi (d.injective e))
    (fun p _ => (d.injective.mem_set_image).trans (hβK p))
    (by
      rw [show frontier (d '' K) = d '' frontier K from (d.toHomeomorph.image_frontier K).symm,
        show β' '' {p | p.1 = 0} = d '' (β '' {p | p.1 = 0}) from (image_image _ _ _).symm]
      exact image_mono hfr)
  obtain ⟨W₁, W₂, j₁, j₂, hglue, -, -, hr₁, hr₂, -, -⟩ :=
    exists_isGluing_both_of_bicollar (L := b) W β' h (δ := 1 / 2) (by norm_num) hhc
      (fun p _ => hβd p) (fun p _ q _ e => hβi (d.injective e)) (fun p _ => hL' p) hhβ hhcov
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩ ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hglue.exists_collarDiffeo (isGluing_glueL_glueR W₁ W₂)
    (CollarDiffeo.refl _) (CollarDiffeo.refl _)
  refine ⟨b, W₁, W₂, d.trans ψ.toDiffeomorph, ?_, fun z hz hm => ?_, fun z hz hm => ?_⟩
  · exact fun z => Manifold.Orientation.PreservesAt.comp (g := ψ.toDiffeomorph)
      (ψ.preserves _) (hdo z) (ψ.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      (d.contMDiff.mdifferentiableAt (by simp))
  · obtain ⟨w, hw⟩ := hm
    have hd : j₂ w = d z := ψ.toDiffeomorph.injective ((hψ₂ w).trans hw)
    have hmem : d z ∈ {x | 0 ≤ h x} := hd ▸ hr₂.subset (mem_range_self w)
    rw [hhK] at hmem
    exact hz (d.injective.mem_set_image.1 hmem)
  · obtain ⟨w, hw⟩ := hm
    have hd : j₁ w = d z := ψ.toDiffeomorph.injective ((hψ₁ w).trans hw)
    have hle : h (d z) ≤ 0 := hd ▸ hr₁.subset (mem_range_self w)
    have hge : 0 ≤ h (d z) := hhK.symm.subset (mem_image_of_mem d (interior_subset hz))
    have h0 : h (d z) = 0 := le_antisymm hle hge
    obtain ⟨p, hp, hpz⟩ := hhcov (d z) (by rw [h0]; norm_num)
    have hp0 : p.1 = 0 := by rw [← hhβ p hp, hpz, h0]
    have hz' : β p = z := d.injective hpz
    have hev : ∀ᶠ q in 𝓝 p, β q ∈ K :=
      (hβ.contMDiff.continuous.continuousAt.eventually
        (isOpen_interior.mem_nhds (hz'.symm ▸ hz))).mono fun q hq => interior_subset hq
    have hneg : Tendsto (fun t : ℝ => (-t, p.2)) (𝓝[>] 0) (𝓝 p) := by
      have hc : Continuous fun t : ℝ => ((-t, p.2) : ℝ × L.carrier) := by fun_prop
      refine (hc.tendsto' 0 p ?_).mono_left nhdsWithin_le_nhds
      exact Prod.ext (by simp [hp0]) rfl
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨t, ht, htK⟩ := (hpos.and (hneg.eventually hev)).exists
    have := (hβK _).1 htK
    simp only [mem_Ioi] at ht
    linarith

end HandleCalculus

end BordismB
