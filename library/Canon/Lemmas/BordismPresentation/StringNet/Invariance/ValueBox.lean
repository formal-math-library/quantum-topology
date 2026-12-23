import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Generic
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Affine
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink
import Canon.Lemmas.BordismPresentation.StringNet.Value.Exists

/-!
# Squares in general position

Between two boxes round a point of a disc there is a square, a disc of its own, in which a given
graph has a value.

## Main results

* `BordismPresentation.StringNets.exists_valueBox`: the square.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {g : ℂ → S}

/-- **A square in general position round a small box**: in coordinates of a disc there is a
parallelogram between two boxes round a point, a disc in which a given graph has a value. -/
theorem exists_valueBox {U₀ : Set S} (hd : IsEmbeddedDisc σ U₀ g) (G : ColouredGraph C σ U)
    {m : ℂ} {s : ℝ} (hs : 0 < s) (hsub : centredBox m (3 * s) ⊆ openUnitSquare) :
    ∃ A : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det A.linear ∧ A '' unitSquare ⊆ centredBox m (3 * s) ∧
      centredBox m s ⊆ A '' openUnitSquare ∧ IsEmbeddedDisc σ U₀ (g ∘ A) ∧
      ∃ L y, HasValue G.toGraphData (g ∘ A) unitSquare L y := by
  obtain ⟨c, hre, him, htr⟩ := exists_isTransverse_box (fun _ : Unit => G) hd
    (s := 2 * s) (δ := s / 2) (by linarith) (half_pos hs)
    ((centredBox_subset (by simp; linarith) (by simp; linarith)).trans hsub : centredBox m _ ⊆ _)
  set R : ℂ → ℂ := fun y => (c - (4 * s) • squareCentre) + (4 * s) • (y - 0) with hR
  let A : ℂ →ᵃ[ℝ] ℂ :=
    ((4 * s) • LinearMap.id).toAffineMap + AffineMap.const ℝ ℂ (c - (4 * s) • squareCentre)
  have hAR : ⇑A = R := funext fun y => by simp [A, R]; ring
  have hA : 0 < LinearMap.det A.linear := by
    simp [A]
    positivity
  obtain ⟨B, hB, hBdet⟩ := exists_affineEquiv A hA
  have hBA : ⇑B = ⇑A := congrArg (fun F : ℂ →ᵃ[ℝ] ℂ => ⇑F) hB
  -- the square is carried to the box
  have hsq : ∀ y, R y ∈ centredBox c (2 * s) ↔ y ∈ unitSquare := fun y => by
    simp only [centredBox, unitSquare, Complex.mem_reProdIm, mem_Icc, R, squareCentre,
      Complex.real_smul, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
      Complex.zero_im]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have himage : B '' unitSquare = centredBox c (2 * s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hBA, hAR]
      exact (hsq x).2 hx
    · intro hy
      refine ⟨B.symm y, (hsq _).1 ?_, B.apply_symm_apply y⟩
      rwa [← hAR, ← hBA, B.apply_symm_apply]
  have hbig : centredBox c (2 * s) ⊆ centredBox m (3 * s) :=
    centredBox_subset (by linarith) (by linarith)
  have hopen : centredBox m s ⊆ A '' openUnitSquare := by
    rw [← hBA, ← interior_unitSquare, ← (affineEquiv_frontier B unitSquare).2, himage]
    exact centredBox_subset_interior (by linarith) (by linarith)
  have hmaps : MapsTo R unitSquare unitSquare := fun y hy =>
    openUnitSquare_subset (hsub (hbig ((hsq y).2 hy)))
  have hdisc : IsEmbeddedDisc σ U₀ (g ∘ A) := hAR ▸ isEmbeddedDisc_comp hd
    (by fun_prop) (fun y y' e => by simpa [R, hs.ne'] using e) hmaps
    (fun y hy => hsub (hbig ((hsq y).2 (openUnitSquare_subset hy))))
    (isSignedAffineSelectionAt_coneMap isPositiveConeMap_id (by positivity) _ 0)
  obtain ⟨L, y, hy⟩ := exists_hasValue G hd
    (isPiece_centredBox ((hbig.trans hsub).trans openUnitSquare_subset)) (htr ())
  rw [← himage] at hy
  have hy' := hasValue_of_image_affine B hBdet hy
  rw [hBA] at hy'
  exact ⟨A, hA, hBA ▸ himage ▸ hbig, hopen, hdisc, _, _, hy'⟩

end BordismPresentation.StringNets
