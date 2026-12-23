/-
Greene's theorem on lens space surgery knots: the reduction to positive slopes.
-/
import Canon.DehnSurgery.LensSpaceRealization.Proofs.Reductions
import Canon.Knot.SphereMirror
import Canon.Lemmas.FloerLinks.Staircase.Proofs.LensSurgery
import Canon.Lemmas.GridConcordance.Mirror.SignedHatMirror
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror

/-!
# Lens space surgery knots from positive slopes and Alexander polynomials

Two knots with lens space surgeries of positive integer slope and one Alexander polynomial have
the same hat grid homology.  A negative slope is a positive slope on the mirror image, and the
hat grid homology of the mirror image in bidegree `(d, s)` is that of the knot in `(-d, -s)`.  So
Greene's theorem on the knot Floer homology of knots with lens space surgeries follows when every
surgery of slope `n ≥ 2` giving a lens space is realised by a doubly primitive knot with the
Alexander polynomial of the given knot.

## Main results

* `Knot.nonempty_gridHomology_equiv_of_sphereMirror`: equal homology of mirror images.
* `Knot.exists_isDoublyPrimitive_surgery_gridHomology_of_pos_slope`: the reduction.
-/

open Metric
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace Knot

open SphereTunnel (S3)

attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

/-- The image under the reflection of the sphere is the mirror image. -/
theorem mapDiffeo_reflect_eq_sphereMirror {m : ℕ} (L : Link (𝓡 3) S3 m) :
    L.mapDiffeo Braid.reflectDiffeomorph = L.sphereMirror :=
  Link.ext fun _ _ => Subtype.ext rfl

/-- Over the field of two elements the hat homology of the reflected diagram in bidegree `(d, s)`
has the dimension of that of the diagram in `(-d, -s)`. -/
theorem finrank_gridHomology_reflectCols_two {m : ℕ} (G : Grid.Diagram m)
    (hG : ∀ i j, G.comp i = G.comp j) (c : Fin m) (d s : ℤ) :
    Module.finrank (ZMod 2) ((GridConcordance.reflectCols G).gridHomology (ZMod 2) (fun _ => 1)
        {c} d fun _ => (s : ℚ)) =
      Module.finrank (ZMod 2) (G.gridHomology (ZMod 2) (fun _ => 1) {c} (-d)
        fun _ => ((-s : ℤ) : ℚ)) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  obtain ⟨S⟩ := Grid.nonempty_signAssignment m
  rw [Grid.Diagram.gridHomology_eq_of_two_eq_zero _ h2 (fun _ => 1) S.sign,
    Grid.Diagram.gridHomology_eq_of_two_eq_zero _ h2 (fun _ => 1) S.sign]
  exact (GridConcordance.finrank_gridHomology_singleton_reflectCols (ZMod 2) G hG S S c c d
    (s : ℚ)).trans (GridConcordance.finrank_gridHomology_congr _ _ _ rfl (by push_cast; ring))

/-- **Equal hat homology passes to mirror images.**  If the mirror images of two knots have
isomorphic hat grid homology in every bidegree, so have the knots. -/
theorem nonempty_gridHomology_equiv_of_sphereMirror {K B : Link (𝓡 3) S3 1}
    (h : ∀ (a b : ℕ) (G : Grid.Diagram a) (G' : Grid.Diagram b), G.Presents K.sphereMirror →
      G'.Presents B.sphereMirror → ∀ (i : Fin a) (j : Fin b) (d s : ℤ),
        Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) {i} d (fun _ => (s : ℚ)) ≃ₗ[ZMod 2]
          G'.gridHomology (ZMod 2) (fun _ => 1) {j} d (fun _ => (s : ℚ))))
    {a b : ℕ} {G : Grid.Diagram a} {G' : Grid.Diagram b} (hG : G.Presents K) (hG' : G'.Presents B)
    (i : Fin a) (j : Fin b) (d s : ℤ) :
    Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) {i} d (fun _ => (s : ℚ)) ≃ₗ[ZMod 2]
      G'.gridHomology (ZMod 2) (fun _ => 1) {j} d (fun _ => (s : ℚ))) := by
  have := G.finite_gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (s : ℚ)
  have := G'.finite_gridHomology (ZMod 2) (fun _ => 1) {j} d fun _ => (s : ℚ)
  obtain ⟨e⟩ := h _ _ _ _ (GridConcordance.presents_reflectCols hG)
    (GridConcordance.presents_reflectCols hG') i j (-d) (-s)
  have := e.finrank_eq
  rw [finrank_gridHomology_reflectCols_two G hG.comp_eq,
    finrank_gridHomology_reflectCols_two G' hG'.comp_eq, neg_neg, neg_neg] at this
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq this

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L}

/-- An oriented lens space is homeomorphic to the quotient of the sphere. -/
theorem nonempty_homeomorph_lensSpace_of_isOrientedLensSpace {p : ℕ} {q : ℤ}
    (hL : Manifold3.IsOrientedLensSpace p q oL) : Nonempty (L ≃ₜ Manifold3.LensSpace p q) := by
  obtain ⟨-, π, hπ, -⟩ := hL
  obtain ⟨e, -⟩ := hπ.exists_homeomorph_lensSpace
  exact ⟨e.symm⟩

/-- **Greene's theorem on lens space surgery knots from its positive case.**  If every surgery of
slope `n ≥ 2` that gives an oriented `L(n, q)` is realised by a doubly primitive knot with the
normalised Alexander polynomial of the given knot, then every integral surgery giving a lens
space is realised by a doubly primitive knot with the hat grid homology of the given knot.

Route: the staircase of a knot with a positive lens space surgery is determined by the Alexander
polynomial (`FloerLinks.Staircase.nonempty_gridHomology_equiv_of_lensSurgery`); a negative
slope is the mirror image, whose hat grid homology is that of the knot in opposite bidegrees. -/
theorem exists_isDoublyPrimitive_surgery_gridHomology_of_pos_slope
    (hpos : ∀ (K : Link (𝓡 3) S3 1) (T : Tube K), T.IsZeroFramed → ∀ (n : ℕ) (q : ℤ), 2 ≤ n →
      IsCoprime (n : ℤ) q →
      ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM →
      ∀ {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
        [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L),
      Manifold3.IsOrientedLensSpace n q oL → ∀ h : M ≃ₜ L, oM.HomeomorphPreserves oL h →
      ∃ (B : Link (𝓡 3) S3 1) (T' : Tube B) (M' : Type) (_ : TopologicalSpace M')
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M') (_ : IsManifold (𝓡 3) ∞ M')
        (oM' : Manifold.Orientation (𝓡 3) M') (h' : M' ≃ₜ L),
        IsDoublyPrimitive B ∧ T'.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![(n : ℤ)] ![1] oM' ∧
          oM'.HomeomorphPreserves oL h' ∧
          ∃ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ ∧
            Alexander.IsNormalizedAlexanderPolynomial ↥B.complement Δ)
    (p : ℕ) (q : ℤ) (hp : 2 ≤ p) (hpq : IsCoprime (p : ℤ) q)
    (hL : Manifold3.IsOrientedLensSpace p q oL)
    (K : Link (𝓡 3) S3 1) (T : Tube K) (hT : T.IsZeroFramed) (n : ℤ)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM)
    (h : M ≃ₜ L) (hh : oM.HomeomorphPreserves oL h) :
    ∃ (B : Link (𝓡 3) S3 1) (T' : Tube B)
      (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M')
      (_ : IsManifold (𝓡 3) ∞ M') (oM' : Manifold.Orientation (𝓡 3) M') (h' : M' ≃ₜ L),
      IsDoublyPrimitive B ∧ T'.IsZeroFramed ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![n] ![1] oM' ∧
        oM'.HomeomorphPreserves oL h' ∧
        (∃ (a : ℕ) (G : Grid.Diagram a), G.Presents K) ∧
        (∃ (b : ℕ) (G' : Grid.Diagram b), G'.Presents B) ∧
        ∀ (a b : ℕ) (G : Grid.Diagram a) (G' : Grid.Diagram b), G.Presents K → G'.Presents B →
          ∀ (i : Fin a) (j : Fin b) (d s : ℤ),
            Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) {i} d (fun _ => (s : ℚ)) ≃ₗ[ZMod 2]
              G'.gridHomology (ZMod 2) (fun _ => 1) {j} d (fun _ => (s : ℚ))) := by
  obtain ⟨eL⟩ := nonempty_homeomorph_lensSpace_of_isOrientedLensSpace hL
  have hn := natAbs_eq_of_surgery_homeomorph_lensSpace hT hM hL h
  rcases (show n = (p : ℤ) ∨ n = -(p : ℤ) by omega) with rfl | rfl
  · obtain ⟨B, T', M', i₁, i₂, i₃, oM', h', hB, hT', hM', hh', Δ, hΔ, hΔ'⟩ :=
      hpos K T hT p q hp hpq oM hM oL hL h hh
    exact ⟨B, T', M', i₁, i₂, i₃, oM', h', hB, hT', hM', hh',
      FloerLinks.Staircase.nonempty_gridHomology_equiv_of_lensSurgery hT hT' (by omega)
        (by omega) hM hM' (by omega) (by omega) hpq hpq (h.trans eL) (h'.trans eL) hΔ hΔ'⟩
  -- the mirror image
  obtain ⟨T₀, hT₀, hM₀⟩ := exists_mirror_surgery hT hM
  rw [neg_neg] at hM₀
  obtain ⟨hp0, π, hπ, ho⟩ := hL
  rw [show Manifold3.complexCoordinates = Manifold3.coordSphere from
    funext fun x => Subtype.ext rfl] at hπ
  obtain ⟨π', hπ', ho'⟩ := Manifold3.exists_projection_neg hπ ho (Int.ModEq.refl (-q))
  have hL' : Manifold3.IsOrientedLensSpace p (-q) (-oL) :=
    ⟨hp0, π', by rw [show Manifold3.complexCoordinates = Manifold3.coordSphere from
      funext fun x => Subtype.ext rfl]; exact hπ', ho'⟩
  obtain ⟨eL'⟩ := nonempty_homeomorph_lensSpace_of_isOrientedLensSpace hL'
  obtain ⟨B, T', M', i₁, i₂, i₃, oM', h', hB, hT', hM', hh', Δ, hΔ, hΔ'⟩ :=
    hpos _ T₀ hT₀ p (-q) hp hpq.neg_right (-oM) hM₀ (-oL) hL' h hh.neg_neg
  obtain ⟨hK₀, hB₀, hiso⟩ := FloerLinks.Staircase.nonempty_gridHomology_equiv_of_lensSurgery
    hT₀ hT' (by omega) (by omega) hM₀ hM' (by omega) (by omega) hpq.neg_right hpq.neg_right
    (h.trans eL') (h'.trans eL') hΔ hΔ'
  obtain ⟨T'', hT'', hM''⟩ := exists_mirror_surgery hT' hM'
  have hmm := LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq (k := 1)
  refine ⟨B.mapDiffeo Braid.reflectDiffeomorph, T'', M', i₁, i₂, i₃, -oM', h', hB.mapDiffeo _,
    hT'', hM'', ?_, ?_, ?_, fun a b G G' hG hG' i j d s => ?_⟩
  · have := hh'.neg_neg
    rwa [Manifold.Orientation.neg_neg] at this
  · obtain ⟨a, E, hE⟩ := hK₀
    rw [mapDiffeo_reflect_eq_sphereMirror] at hE
    exact ⟨a, _, hmm K ▸ GridConcordance.presents_reflectCols hE⟩
  · obtain ⟨b, E, hE⟩ := hB₀
    rw [mapDiffeo_reflect_eq_sphereMirror]
    exact ⟨b, _, GridConcordance.presents_reflectCols hE⟩
  · rw [mapDiffeo_reflect_eq_sphereMirror] at hG'
    refine nonempty_gridHomology_equiv_of_sphereMirror (fun a b G G' hG hG' => hiso a b G G'
      ?_ ?_) hG hG' i j d s
    · rwa [mapDiffeo_reflect_eq_sphereMirror]
    · rwa [hmm] at hG'

end Knot

end
