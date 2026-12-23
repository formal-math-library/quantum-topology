/-
Bands carried along an injective map with boundedly many pieces.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandFamily
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedronImage
import Canon.Manifold3.SphereRecognition

/-!
# Images of bands

An injective continuous map with boundedly many pieces takes a hull of four points with an affine
height to boundedly many hulls with affine heights: a triangulation of the hull makes the map
affine on each simplex, and the height factors through it by injectivity.  So the image of the
closed band of a family is again a union of boundedly many hulls with affine heights.

## Main results

* `LowDimensionalTopology.Tower.HasPiecesOn.exists_image_hulls`: one hull.
* `LowDimensionalTopology.Tower.IsBandFamily.exists_image`: a band.

This file contains auxiliary lemmas only.
-/

open Set Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

/-- An affine function constant on the fibres of an affine map in a convex set factors through
it. -/
theorem exists_affine_factor {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {Z : Set V} (hZ : Convex ℝ Z) (B : V →ᵃ[ℝ] W)
    (g : V →ᵃ[ℝ] ℝ) (hg : ∀ x ∈ Z, ∀ y ∈ Z, B x = B y → g x = g y) :
    ∃ g' : W →ᵃ[ℝ] ℝ, ∀ x ∈ Z, g' (B x) = g x := by
  obtain ⟨G, hG⟩ := exists_affine_leftInverse (hZ.affine_image (B.prod g))
    (AffineMap.fst : W × ℝ →ᵃ[ℝ] W) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      exact Prod.ext h (hg x hx y hy h))
  exact ⟨AffineMap.snd.comp G, fun x hx => congrArg Prod.snd (hG _ (mem_image_of_mem _ hx))⟩

/-- **The image of a hull with a height.**  An injective continuous map with `L` pieces takes a
hull of four points with an affine height to boundedly many hulls with affine heights. -/
theorem HasPiecesOn.exists_image_hulls {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {L : ℕ} {f : U → W}
    {X : Set U} (hp : HasPiecesOn L f X) (hf : ContinuousOn f X) (hinj : InjOn f X)
    {C : Finset U} (hC : C.card ≤ 4) (hCX : convexHull ℝ (C : Set U) ⊆ X) (h : U →ᵃ[ℝ] ℝ) :
    ∃ F : Finset (Finset W), F.card ≤ (130 + 2 * (Module.finrank ℝ W * L ^ 2)) ^ 12 ∧
      (∀ u ∈ F, u.card ≤ 4) ∧
      f '' convexHull ℝ (C : Set U) = ⋃ u ∈ F, convexHull ℝ (u : Set W) ∧
      ∀ u ∈ F, ∃ h' : W →ᵃ[ℝ] ℝ, ∀ x ∈ convexHull ℝ (C : Set U),
        f x ∈ convexHull ℝ (u : Set W) → h' (f x) = h x := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp, by simp, by simp⟩
  -- the hull is the image of one of space
  obtain ⟨e⟩ : Nonempty (C ↪ Fin 4) := Function.Embedding.nonempty_of_card_le (by simpa using hC)
  have : Nonempty C := hne.to_subtype
  obtain ⟨α, c, hα⟩ := exists_affineMap_corners fun j => (Function.invFun e j : C).1
  have hQ : range (fun j => (Function.invFun e j : C).1) = (C : Set U) := by
    rw [show (fun j => (Function.invFun e j : C).1) = Subtype.val ∘ Function.invFun e from rfl,
      range_comp, (Function.invFun_surjective e.injective).range_eq, image_univ,
      Subtype.range_coe_subtype]
    rfl
  rw [hQ] at hα
  have hmaps : MapsTo α (convexHull ℝ (range c)) X := fun x hx => hCX (hα ▸ mem_image_of_mem α hx)
  obtain ⟨T, hcard, hT, -, hun, -⟩ := (isPolyhedronWith_convexHull c).exists_complex_affine
    ((hp.comp (hasPiecesOn_affine α _) hmaps).mono (mul_one L).le)
    (hf.comp α.continuous_of_finiteDimensional.continuousOn hmaps)
  choose! B hB using fun s hs => (hT s hs).2.2.2.2
  refine ⟨T.image fun s => s.image (B s),
    Finset.card_image_le.trans (hcard.trans (Nat.pow_le_pow_left (by omega) 12)),
    fun u hu => ?_, ?_, fun u hu => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hu
    exact Finset.card_image_le.trans (hT s hs).2.1
  · rw [← hα, ← image_comp, hun, image_iUnion₂, Finset.set_biUnion_finset_image]
    refine iUnion₂_congr fun s hs => ?_
    rw [(hB s hs).image_eq, (B s).image_convexHull, Finset.coe_image]
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hu
    have hsub : convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ convexHull ℝ (range c) :=
      hun ▸ subset_iUnion₂_of_subset s hs subset_rfl
    obtain ⟨g', hg'⟩ := exists_affine_factor (convex_convexHull ℝ _) (B s) (h.comp α)
      fun x hx y hy hxy => congrArg h (hinj (hmaps (hsub hx)) (hmaps (hsub hy))
        ((hB s hs hx).trans (hxy.trans (hB s hs hy).symm)))
    refine ⟨g', fun x hx hfx => ?_⟩
    rw [Finset.coe_image, ← (B s).image_convexHull] at hfx
    obtain ⟨z, hz, hzx⟩ := hfx
    rw [← hzx, hg' z hz]
    exact congrArg h (hinj (hmaps (hsub hz)) (hCX hx) ((hB s hs hz).trans hzx))

/-- **The image of a band.**  An injective continuous map with `L` pieces of the space of a list
takes the closed band of a family to boundedly many hulls with affine heights. -/
theorem IsBandFamily.exists_image {dY d : ℕ × List (List ℕ)} {K L : ℕ}
    {E : (Fin (d.1 + 1) → ℝ) → Fin (dY.1 + 1) → ℝ} (hE : ContinuousOn E (tetrahedraSpace d))
    (hinj : InjOn E (tetrahedraSpace d)) (hp : HasPiecesOn L E (tetrahedraSpace d))
    {S : Set (tetrahedraSpace d)} {c : S × ℝ → tetrahedraSpace d} (hc : IsBandFamily K S c) :
    ∃ F : Finset (Finset (Fin (dY.1 + 1) → ℝ)),
      F.card ≤ (K + L + dY.1 + 10) ^ 61 ∧ (∀ C ∈ F, C.card ≤ 4) ∧
      E '' (Subtype.val '' (c '' {p | |p.2| ≤ 1})) = ⋃ C ∈ F, convexHull ℝ (C : Set _) ∧
      ∀ C ∈ F, ∃ h : (Fin (dY.1 + 1) → ℝ) →ᵃ[ℝ] ℝ, ∀ p : S × ℝ, |p.2| ≤ 1 →
        E (c p) ∈ convexHull ℝ (C : Set (Fin (dY.1 + 1) → ℝ)) → h (E (c p)) = p.2 := by
  classical
  obtain ⟨F, hFcard, hF4, hband, hheight⟩ := hc.exists_hulls
  choose! h hh using hheight
  have hsub : ∀ C ∈ F, convexHull ℝ (C : Set (Fin (d.1 + 1) → ℝ)) ⊆ tetrahedraSpace d :=
    fun C hC x hx => by
      obtain ⟨y, -, rfl⟩ := hband.superset (mem_iUnion₂.2 ⟨C, hC, hx⟩)
      exact y.2
  choose! G hGcard hG4 hGim hGh using fun C hC =>
    hp.exists_image_hulls hE hinj (hF4 C hC) (hsub C hC) (h C)
  refine ⟨F.biUnion G, ?_, fun C hC => ?_, ?_, fun C hC => ?_⟩
  · set x := K + L + dY.1 + 10 with hx
    clear_value x
    have hx0 : 10 ≤ x := by omega
    have hbase : 130 + 2 * (Module.finrank ℝ (Fin (dY.1 + 1) → ℝ) * L ^ 2) ≤ x ^ 5 := by
      rw [Module.finrank_fin_fun]
      have h3 : 10 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hx0 3
      have h5 : 10 * 10 * x ^ 3 ≤ x ^ 5 :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx0 hx0)).trans_eq (by ring)
      have hL : (dY.1 + 1) * L ^ 2 ≤ x ^ 3 :=
        (Nat.mul_le_mul (by omega : dY.1 + 1 ≤ x)
          (Nat.pow_le_pow_left (by omega : L ≤ x) 2)).trans_eq (by ring)
      omega
    calc (F.biUnion G).card ≤ F.card * (x ^ 5) ^ 12 := Finset.card_biUnion_le_card_mul _ _ _
          fun C hC => (hGcard C hC).trans (Nat.pow_le_pow_left hbase 12)
      _ ≤ x * (x ^ 5) ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ = x ^ 61 := by ring
  · obtain ⟨D, hD, hCD⟩ := Finset.mem_biUnion.1 hC
    exact hG4 D hD C hCD
  · rw [hband, image_iUnion₂, Finset.set_biUnion_biUnion]
    exact iUnion₂_congr fun D hD => hGim D hD
  · obtain ⟨D, hD, hCD⟩ := Finset.mem_biUnion.1 hC
    obtain ⟨h', hh'⟩ := hGh D hD C hCD
    refine ⟨h', fun p hp hmem => ?_⟩
    obtain ⟨z, hz, hzp⟩ := (hGim D hD).superset (mem_iUnion₂.2 ⟨C, hCD, hmem⟩)
    obtain rfl : z = c p := hinj (hsub D hD hz) (c p).2 hzp
    exact (hh' _ hz hmem).trans (hh D hD p hp hz)

end LowDimensionalTopology.Tower
