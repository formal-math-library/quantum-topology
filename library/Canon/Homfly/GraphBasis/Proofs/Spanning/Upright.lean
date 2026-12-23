/-
Diffeomorphisms of space with compact support that follow families, and setting squares upright.
-/
import Canon.Bridge.Proofs.CGP.State.Value.Moves
import Canon.Lemmas.Skein.BallSign
import Canon.Other.Proofs.Lemmas.Knot.Isotopies

/-!
# Supported diffeomorphisms of space

A smooth family of injective immersions of an open set of space into itself that starts at the
identity is followed on a compact set by a diffeomorphism of space with compact support in the
open set.  So finitely many squares in an open set are set upright by such a diffeomorphism.

## Main results

* `SkeinStructure.GraphBasis.exists_supported_diffeomorph`: the diffeomorphism of a family.
* `SkeinStructure.GraphBasis.exists_upright_diffeomorph`: squares set upright.
-/

open Set Function
open Canon RibbonGraphB RibbonGraphB.Exists
open Skein (ofCoords3 coords3_ofCoords3 ofCoords3_coords3)
open Knot (coords3)
open scoped ContDiff Manifold

noncomputable section

namespace SkeinStructure.GraphBasis

/-- The map of space in coordinates at the end of an ambient isotopy, as a diffeomorphism. -/
theorem exists_diffeomorph_coords (ψ : AmbientIsotopy) :
    ∃ g : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∀ p, g p = coords3 (ψ.toFun 1 (ofCoords3 p))) ∧
      ∀ p, 0 < det3 (fderiv ℝ g p (1, 0, 0)) (fderiv ℝ g p (0, 1, 0))
        (fderiv ℝ g p (0, 0, 1)) := by
  let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => coords3 (ψ.toFun 1 (ofCoords3 p))
  let f' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => coords3 (ψ.invFun 1 (ofCoords3 p))
  have hf : ContDiff ℝ ∞ f :=
    coords3.contDiff.comp ((ψ.smooth_at 1).comp ofCoords3.contDiff)
  have hf' : ContDiff ℝ ∞ f' := coords3.contDiff.comp
    ((ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).comp ofCoords3.contDiff)
  refine ⟨⟨⟨f, f', fun p => by simp [f, f', ψ.left_inv], fun p => by simp [f, f', ψ.right_inv]⟩,
    hf.contMDiff, hf'.contMDiff⟩, fun p => rfl, fun p => ?_⟩
  show 0 < det3 (fderiv ℝ f p (1, 0, 0)) (fderiv ℝ f p (0, 1, 0)) (fderiv ℝ f p (0, 0, 1))
  have hd : fderiv ℝ f p = coords3.comp ((fderiv ℝ (ψ.toFun 1) (ofCoords3 p)).comp ofCoords3) :=
    (coords3.hasFDerivAt.comp p
      ((((ψ.smooth_at 1).differentiable (by simp)) _).hasFDerivAt.comp p
        ofCoords3.hasFDerivAt)).fderiv
  rw [hd]
  have h := ψ.det_fderiv_pos 1 (ofCoords3 p)
  refine h.trans_eq ((Skein.det3_coords3_eq_det _).symm.trans ?_)
  simp [Skein.ofCoords3_apply, GaussLinking.det3, det3]

/-- **The diffeomorphism of a family.** -/
theorem exists_supported_diffeomorph {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    {θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hθ : ContDiffOn ℝ ∞ (uncurry θ) (univ ×ˢ O)) (hmaps : ∀ u, MapsTo (θ u) O O)
    (hinj : ∀ u, InjOn (θ u) O) (hdiff : ∀ u, ∀ p ∈ O, Injective (fderiv ℝ (θ u) p))
    (h0 : EqOn (θ 0) id O) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ (g : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (C : Set (ℝ × ℝ × ℝ)), IsCompact C ∧ C ⊆ O ∧
      (∀ x ∉ C, g x = x) ∧
      (∀ p, 0 < det3 (fderiv ℝ g p (1, 0, 0)) (fderiv ℝ g p (0, 1, 0))
        (fderiv ℝ g p (0, 0, 1))) ∧
      EqOn g (θ 1) K := by
  have hci : Injective (coords3 : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ) := Knot.coords3_injective
  have hoi : Injective (ofCoords3 : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) := fun p q h => by
    simpa using congrArg coords3 h
  set O' : Set (EuclideanSpace ℝ (Fin 3)) := coords3 ⁻¹' O with hO'
  set θ' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun u x => ofCoords3 (θ u (coords3 x)) with hθ'
  obtain ⟨ψ, C, hC, hCO, hfix, hend⟩ := exists_ambientIsotopy_of_openFamily (θ := θ')
    (K := ofCoords3 '' K) (hO.preimage coords3.continuous)
    (ofCoords3.contDiff.comp_contDiffOn (hθ.comp
      (contDiff_fst.prodMk (coords3.contDiff.comp contDiff_snd)).contDiffOn
      fun q hq => ⟨mem_univ _, hq.2⟩))
    (fun u x hx => by simpa [hθ', hO'] using hmaps u hx)
    (fun u x hx y hy h => hci (hinj u hx hy (hoi h)))
    (fun u x hx => by
      have hd : DifferentiableAt ℝ (θ u) (coords3 x) :=
        (((hθ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun q hq => ⟨mem_univ u, hq⟩)).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
      rw [show θ' u = fun x => ofCoords3 (θ u (coords3 x)) from rfl,
        show (fun x => ofCoords3 (θ u (coords3 x))) = ofCoords3 ∘ θ u ∘ coords3 from rfl,
        (ofCoords3.hasFDerivAt.comp x (hd.hasFDerivAt.comp x coords3.hasFDerivAt)).fderiv]
      exact hoi.comp ((hdiff u _ hx).comp hci))
    (fun x hx => by
      show ofCoords3 (θ 0 (coords3 x)) = x
      rw [h0 hx]
      simp)
    (hK.image ofCoords3.continuous)
    (image_subset_iff.2 fun p hp => by simpa [hO'] using hKO hp)
  obtain ⟨g, hg, hdet⟩ := exists_diffeomorph_coords ψ
  refine ⟨g, coords3 '' C, hC.image coords3.continuous, image_subset_iff.2 hCO, fun x hx => ?_,
    hdet, fun p hp => ?_⟩
  · rw [hg, hfix 1 _ fun h => hx ⟨_, h, coords3_ofCoords3 x⟩, coords3_ofCoords3]
  · rw [hg, hend _ (mem_image_of_mem _ hp)]
    simp [hθ']

/-- **Squares set upright.** Finitely many disjoint embedded squares in an open set are set
upright by a diffeomorphism of space with compact support in it. -/
theorem exists_upright_diffeomorph {n : ℕ} {f : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ c, ContDiff ℝ ∞ (f c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Injective (fderiv ℝ (f c) q))
    (hinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, f c q = f c' q' → c = c' ∧ q = q')
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hmem : ∀ c, ∀ q ∈ unitSquare, f c q ∈ O) :
    ∃ (g : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (C : Set (ℝ × ℝ × ℝ)), IsCompact C ∧ C ⊆ O ∧
      (∀ x ∉ C, g x = x) ∧
      (∀ p, 0 < det3 (fderiv ℝ g p (1, 0, 0)) (fderiv ℝ g p (0, 1, 0))
        (fderiv ℝ g p (0, 0, 1))) ∧
      ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => g (f c q)) q (0, 1)).2.2 := by
  obtain ⟨G, hG, hGK, hup⟩ := exists_uprightMove_fixing hf himm hinj hO.isClosed_compl
    fun c q hq h => h (hmem c q hq)
  set K : Set (ℝ × ℝ × ℝ) := ⋃ c, f c '' unitSquare with hKdef
  have hK : IsCompact K := isCompact_iUnion fun c =>
    (isCompact_Icc.prod isCompact_Icc).image (hf c).continuous
  obtain ⟨g, C, hC, hCO, hfix, hdet, heq⟩ := exists_supported_diffeomorph hO
    (θ := fun u x => G u 0 x)
    (hG.contDiff.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).contDiffOn
    (fun u x hx => by
      by_contra h
      have := hG.injective u 0 ((hGK u _ h).trans rfl)
      exact h (this.symm ▸ hx))
    (fun u => (hG.injective u 0).injOn) (fun u p _ => hG.immersion u 0 p)
    (fun x _ => hG.eq_id 0 le_rfl 0 x) hK
    (iUnion_subset fun c => image_subset_iff.2 fun q hq => hmem c q hq)
  refine ⟨g, C, hC, hCO, hfix, hdet, fun c q hq => ?_⟩
  refine (hup c).congr ((g.contMDiff.contDiff.differentiable (by simp)).comp
    ((hf c).differentiable (by simp)))
    (((hG.contDiff_apply 1 0).comp (hf c)).differentiable (by simp)) (fun p hp => ?_) q hq
  exact heq (mem_iUnion.2 ⟨c, mem_image_of_mem _ hp⟩)

end SkeinStructure.GraphBasis

end
