/-
Probes of the state space of the standard handlebody with coefficients in a subring.
-/
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalDimension

/-!
# Probes with coefficients in a subring

The probe of a net of petals above the handlebody is the combination of the brackets with the
outer links, meridians in bands over the holes, by the products of the coefficients of the
polynomial.  So it has its coefficients in every subring that holds these coefficients, and so do
its values on links when the subring holds the parameter and its inverse.

## Main results

* `Canon.BHMVPlanar.exists_probe_mem_span`: the probe, inside the span over a subring of the
  brackets with outer links;
* `Canon.BHMVPlanar.apply_vector_mem_of_mem_span_bracket`: the values of such a combination on
  links.
-/

noncomputable section

open Set Function Polynomial CategoryTheory
open Canon.PlanarMatching (petalSize petalMatching)
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift loopedRow)
open Canon.Skein.GraphModel (bandLevels bandLevels_spec)
open Canon.Skein.SpaceBracket (spaceBracket)
open scoped Manifold

namespace Canon.BHMVPlanar

variable {g : ℕ}

/-- The brackets with the links outside the standard handlebodies. -/
def bracketPairings (A : ℂˣ) (genera : List ℕ) :
    Set (bhmvStateSpace ℂ A genera →ₗ[ℂ] ℂ) :=
  {ψ | ∃ (K : FramedLink (𝓡 3) Space)
    (hK : Disjoint K.image (standardHandlebodyUnion genera : Set Space)),
    ψ = (spaceBracket A).comp (outerPairing ℂ A K hK)}

variable {A : ℂˣ} {R : Subring ℂ}

/-- A combination of brackets with outer links with coefficients in a subring that holds the
parameter and its inverse takes its values on links in the subring. -/
theorem apply_vector_mem_of_mem_span_bracket {genera : List ℕ} (hA : (A : ℂ) ∈ R)
    (hA' : ((A⁻¹ : ℂˣ) : ℂ) ∈ R) {φ : bhmvStateSpace ℂ A genera →ₗ[ℂ] ℂ}
    (hφ : φ ∈ Submodule.span R (bracketPairings A genera))
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) :
    φ (bhmvStateSpace.vector ℂ A L) ∈ R := by
  induction hφ using Submodule.span_induction with
  | mem ψ h =>
    obtain ⟨K, hK, rfl⟩ := h
    let B : Rˣ := ⟨⟨A, hA⟩, ⟨_, hA'⟩, Subtype.ext A.mul_inv, Subtype.ext A.inv_mul⟩
    have hB : Units.map (R.subtype : R →* ℂ) B = A := Units.ext rfl
    rw [LinearMap.comp_apply, outerPairing_vector,
      Skein.joinClass_eq ℂ A (hK.mono_right (image_inSpace_subset L)).symm,
      Skein.SpaceBracket.spaceBracket_mk]
    conv_rhs => rw [← hB]
    rw [Skein.SpaceBracket.linkValue_map B R.subtype]
    exact SetLike.coe_mem _
  | zero => simp
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx => exact mul_mem c.2 hx

variable {δ : ℂ}

/-- Above the handlebody a net has a probe inside the span over the subring of the brackets with
outer links, whose value on the nets of petals is the closure trace round the band, whenever the
products over the values of the rows in the holes divide the polynomial. -/
theorem exists_probe_mem_span (G : Fin g → ℝ × ℝ → ℝ × ℝ)
    (hG : ∀ j m n, ∃ B : PetalBox (netHeight g) (petalCentre j) m n, B.chart = G j)
    (q : ℂ[X]) (hqR : ∀ i, q.coeff i ∈ R) {N : ℕ}
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hdet : ∀ n ≤ N, IsUnit (TL.gramMatrix δ n).det)
    (b : Fin g → ℕ) (E : PlanarMatching 0 (petalSize b)) :
    ∃ F ∈ Submodule.span R (bracketPairings A [g]),
      ∀ (a : Fin g → ℕ), (∀ j, a j + b j ≤ N) →
        (∀ j, Skein.Encircling.rootPoly A (a j + b j) ∣ q) → ∀ D : PlanarMatching 0 (petalSize a),
        F (Submodule.mkQ _ (petalVector A δ a (TL.diagram δ D))) =
          q.eval δ ^ g * TL.closureTrace
            (TL.diagram δ D ≫ TL.petalBand δ a b ≫ TL.diagram δ E.reflect) := by
  classical
  choose B₀ hB₀ using fun j => hG j (b j) (b j)
  choose K hKd hKs using fun jv : Fin g → Fin (q.natDegree + 1) =>
    exists_link_outerNet B₀ E (fun j => bandLevels (jv j : ℕ))
      fun j => (bandLevels_spec (jv j : ℕ)).2
  let c : (Fin g → Fin (q.natDegree + 1)) → R := fun jv => ∏ j, (⟨_, hqR (jv j)⟩ : R)
  refine ⟨∑ jv, c jv • (spaceBracket A).comp (outerPairing ℂ A (K jv) (hKd jv)),
    Submodule.sum_smul_mem _ _ fun jv _ => Submodule.subset_span ⟨_, hKd jv, rfl⟩,
    fun a ha hq D => ?_⟩
  obtain ⟨L, hL⟩ := exists_link_petalNet a D
  choose B hB using fun j => hG j (a j) (b j)
  have hY := four_le_netHeight g
  have hlo := petalProfile_neg_lt (petalSize a)
  have hU := isPlanarTangle_petalBottom a D
  have hd : ∀ jv, Disjoint (inSpace L).image (K jv).image := fun jv =>
    ((hKd jv).mono_right (image_inSpace_subset L)).symm
  have hbox : ∀ jv, Skein.Encircling.HoldsInBoxes (fun j => slabMap (B j).chart)
      (outerSupport B (petalBottom a D) E)
      (fun j => loopedRow (B j).row (bandLevels (jv j : ℕ))) ((inSpace L).union (K jv) (hd jv)) :=
    fun jv => ⟨disjoint_outerSupport B hY (fun p hp => (hU.level_mem hp).2) E, by
      rw [FramedLink.support_union, hL, petalNet_eq, hKs, ← union_assoc, ← image_union,
        ← planarLift_union, petalNet_union_eq B, framed_image_petalMiddle, union_assoc,
        ← iUnion_union_distrib]
      simp only [inBox_loopedRow (fun i => ((B _).abs_row_lt i).trans (by norm_num))
        (fun t ht => ((bandLevels_spec _).2 t ht).trans (by norm_num)), image_union, image_iUnion,
        hB₀, hB]⟩
  choose ι _ coef T hT using fun j => Skein.Encircling.exists_reduces_of_dvd
    (o := standardOrientation 3) (A := A) _ (B j).row (B j).strictMono_row (B j).abs_row_lt q
    (hq j)
  obtain ⟨L', hL', hsum⟩ := Skein.Encircling.exists_sum_reduce q
    (fun j => isPositiveEmbedding_slabMap (B j).contDiff (B j).injective (B j).det_pos)
    (pairwise_disjoint_boxes B) hT (fun _ j _ => bandLevels_spec j) hbox
  have hval : ∀ i, spaceBracket A (SkeinModule.mk (standardOrientation 3) ℂ A (L' i)) =
      (∏ j, δ ^ (T j (i j)).circles) * TL.closureTrace (TL.diagram δ D ≫
        TL.diagram δ (petalMatching fun j => boxDiagram (T j (i j))) ≫
        TL.diagram δ E.reflect) := fun i => by
    rw [Skein.Encircling.mk_eq_pow_smul_of_isPlanarTangle isPositiveEmbedding_slabMap_id
      ((hL' i).2.trans (framed_image_splitTangles B _ E fun j => T j (i j)).symm)
      (isPlanarTangle_petalNet B hY (fun j => T j (i j)) hlo hU E), ← hδ, map_smul,
      Skein.SpaceBracket.spaceBracket_empty, smul_eq_mul, mul_one,
      closureTrace_diagram_comp_comp, zero_add, Finset.prod_pow_eq_pow_sum, ← pow_add,
      add_assoc]
  rw [petalVector_diagram hL]
  change (∑ jv, c jv • (spaceBracket A).comp (outerPairing ℂ A (K jv) (hKd jv)))
    (bhmvStateSpace.vector ℂ A L) = _
  rw [LinearMap.sum_apply]
  have hterm : ∀ jv, (c jv • (spaceBracket A).comp (outerPairing ℂ A (K jv) (hKd jv)))
      (bhmvStateSpace.vector ℂ A L) = spaceBracket A ((∏ j, q.coeff (jv j : ℕ)) •
        SkeinModule.mk _ ℂ A ((inSpace L).union (K jv) (hd jv))) := fun jv => by
    rw [LinearMap.smul_apply, LinearMap.comp_apply, outerPairing_vector,
      Skein.joinClass_eq ℂ A (hd jv), map_smul, Subring.smul_def]
    simp [c]
  rw [Finset.sum_congr rfl fun jv _ => hterm jv, ← map_sum, hsum, map_sum]
  simp only [map_smul, hval, smul_eq_mul, ← mul_assoc, ← Finset.prod_mul_distrib]
  refine sum_prod_closureTrace B D E coef T fun j m m' => ?_
  subst hδ
  exact Skein.Encircling.Reduces.sum_coef_eq isPositiveEmbedding_slabMap_id
    (Skein.SpaceBracket.mk_empty_ne_zero A) (hdet _ (ha j)) (B j).strictMono_row (B j).abs_row_lt
    (hT j) m m'

end Canon.BHMVPlanar

end
