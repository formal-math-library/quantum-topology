/-
Turning the framing of a flat link over.
-/
import Canon.Other.Proofs.Lemmas.Skein.CurveVelocity
import Canon.Other.Proofs.Lemmas.Skein.HorizontalLoop.Profile
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.MovingLoop
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalVector
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlanarRegion

/-!
# Turning over the framing of a flat link

A flat link of a standard handlebody, framed upwards, is isotopic to the one with the same points
framed downwards: the framing turns in the plane normal to the curve.

## Main results

* `Canon.BHMVPlanar.exists_turnedOver`.
-/

noncomputable section

open Set Function Real Bundle
open Canon.Skein (vertical)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

/-- The flat points over a plane set, framed downwards. -/
def loweredLift (S : Set (ℝ × ℝ)) : Set (Space × Space) :=
  {q | (q.1 0, q.1 1) ∈ S ∧ q.1 2 = 0 ∧ q.2 = -vertical}

lemma fderiv_slabMap_id_vertical (p : Space) :
    fderiv ℝ (slabMap id) p vertical = !₂[0, 0, 2] := by
  rw [fderiv_slabMap contDiff_id]
  ext i
  fin_cases i <;> simp [vertical, fderiv_id]

/-- A flat link is isotopic to the one framed downwards on the same points. -/
theorem exists_turnedOver {g : ℕ} {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    {S : Set (ℝ × ℝ)} (hL : (inSpace L).support = framed (𝓡 3) (slabMap id) '' planarLift S) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.IsIsotopic L' ∧
      (inSpace L').support = framed (𝓡 3) (slabMap id) '' loweredLift S := by
  set K := inSpace L with hK
  have hband : ∀ i t, (K.band i t).2 = (!₂[0, 0, 2] : Space) ∧ (K.band i t).proj 2 = 1 / 2 := by
    intro i t
    have hmem : K.band i t ∈ K.support := mem_iUnion.2 ⟨i, t, rfl⟩
    rw [hL] at hmem
    obtain ⟨q, ⟨-, h2, hv⟩, e⟩ := hmem
    rw [← e]
    refine ⟨?_, by simp [h2]⟩
    show mfderiv (𝓡 3) (𝓡 3) (slabMap id) q.1 q.2 = _
    rw [mfderiv_eq_fderiv, hv]
    exact fderiv_slabMap_id_vertical q.1
  let γ : Fin K.numComponents → ℝ → Space := fun i t => (K.band i t).proj
  have hγ : ∀ i, ContDiff ℝ ∞ (γ i) := fun i => (K.contMDiff_curve i).contDiff
  have hd2 : ∀ i t, deriv (γ i) t 2 = 0 := fun i t => by
    have h := ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      ((hγ i).differentiable (by simp) t).hasDerivAt)
    have h' : HasDerivAt ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ) ∘ γ i) 0 t :=
      (hasDerivAt_const t (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => (hband i u).2)
    exact h.unique h'
  have hd0 : ∀ i t, deriv (γ i) t ≠ 0 := fun i t h => by
    have := K.isFramedLinkBand.independent i t
    rw [curveVelocity_eq_deriv] at this
    exact this.ne_zero 0 h
  let σ : ℝ → ℝ := fun s => π * smoothTransition s
  let Φ : Fin K.numComponents → ℝ × ℝ → TangentBundle (𝓡 3) Space := fun i q =>
    ⟨γ i q.2, !₂[-(sin (σ q.1) * deriv (γ i) q.2 1), sin (σ q.1) * deriv (γ i) q.2 0,
      2 * cos (σ q.1)]⟩
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (Φ i) := fun i => by
    have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ => deriv (γ i) q.2 :=
      (contDiff_infty_iff_deriv.1 (hγ i)).2.comp contDiff_snd
    have hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 :=
      contDiff_const.mul (smoothTransition.contDiff.comp contDiff_fst)
    refine Skein.PlanePicture.contMDiff_framedPoints ((hγ i).comp contDiff_snd)
      (contDiff_euclidean.2 fun k => ?_)
    fin_cases k
    exacts [(hσ.sin.mul ((contDiff_euclidean.1 hd) 1)).neg,
      hσ.sin.mul ((contDiff_euclidean.1 hd) 0), contDiff_const.mul hσ.cos]
  have hfam : FramedLink.IsSmoothFamily Φ := ⟨hsm, fun s =>
    ⟨fun i => (hsm i).comp (contDiff_const.prodMk contDiff_id).contMDiff,
    fun i t => by
      have e : γ i (t + 1) = γ i t := K.periodic_curve i t
      have e' : deriv (γ i) (t + 1) = deriv (γ i) t := by
        rw [← deriv_comp_add_const]
        exact congrArg (fun f => deriv f t) (funext (K.periodic_curve i))
      show (⟨γ i (t + 1), _⟩ : TangentBundle (𝓡 3) Space) = ⟨γ i t, _⟩
      rw [e, e'],
    K.isFramedLinkBand.injective, fun i t => ?_⟩⟩
  swap
  · show LinearIndependent ℝ (M := Space) ![curveVelocity (𝓡 3) (γ i) t, (Φ i (s, t)).2]
    rw [curveVelocity_eq_deriv, LinearIndependent.pair_iff]
    intro a b hab
    set d := deriv (γ i) t with hd
    have e0 := congrArg (fun p : Space => p 0) hab
    have e1 := congrArg (fun p : Space => p 1) hab
    have e2 := congrArg (fun p : Space => p 2) hab
    simp [show d 2 = 0 from hd2 i t] at e0 e1 e2
    have hpos : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
      by_contra! h
      refine hd0 i t (PiLp.ext fun k => ?_)
      fin_cases k
      exacts [h.1, h.2, hd2 i t]
    have hsq : d 0 ^ 2 + d 1 ^ 2 ≠ 0 := by
      rcases hpos with h | h <;> positivity
    have ha : a = 0 := by
      have : a * (d 0 ^ 2 + d 1 ^ 2) = 0 := by linear_combination d 0 * e0 + d 1 * e1
      exact (mul_eq_zero.1 this).resolve_right hsq
    subst ha
    refine ⟨rfl, ?_⟩
    rcases e2 with hb | hc
    · exact hb
    have hs : sin (σ s) ≠ 0 := fun h => by
      have := sin_sq_add_cos_sq (σ s)
      rw [h, hc] at this
      norm_num at this
    rcases hpos with h | h
    · exact (mul_eq_zero.1 (show b * (sin (σ s) * d 0) = 0 by linear_combination e1)).resolve_right
        (mul_ne_zero hs h)
    · exact (mul_eq_zero.1 (show b * (sin (σ s) * d 1) = 0 by linear_combination -e0)).resolve_right
        (mul_ne_zero hs h)
  have : Nonempty (standardHandlebodyUnion [g]) := ⟨⟨(!₂[0, 0, 1 / 2] : Space),
    mem_union_singleton.2 ⟨mem_planarRegion.2 ⟨by simp; positivity, fun i => by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [i.val.cast_nonneg (α := ℝ)]⟩,
      by simp; norm_num⟩⟩⟩
  have himage : ∀ s, (hfam.member s).image ⊆ range
      (Subtype.val : standardHandlebodyUnion [g] → Space) := fun s x hx => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact Subtype.range_coe_subtype ▸ image_inSpace_subset L (K.proj_band_mem_image i t)
  obtain ⟨Ψ, hΨ, hΨΦ⟩ := hfam.exists_lift contMDiff_subtype_val Subtype.val_injective
    (ManifoldOrientation.bijective_differential_val _) himage
  have hm : ∀ s, (inSpace (hΨ.member s)).support = (hfam.member s).support := fun s => by
    rw [inSpace, FramedLink.support_map]
    exact hΨΦ s
  have h0 : (hfam.member 0).support = K.support := by
    refine iUnion_congr fun i => congrArg range (funext fun t => ?_)
    show (⟨γ i t, _⟩ : TangentBundle (𝓡 3) Space) = K.band i t
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    rw [(hband i t).1]
    show (!₂[_, _, _] : Space) = !₂[0, 0, 2]
    ext k
    fin_cases k <;> simp [σ]
  refine ⟨hΨ.member 1, .trans _ _ _ (isIsotopic_of_inSpace_support_eq ((hm 0).trans h0).symm)
    hΨ.isIsotopic, (hm 1).trans ?_⟩
  have h1 : ∀ i t, Φ i (1, t) = ⟨γ i t, !₂[0, 0, -2]⟩ := fun i t => by
    simp [Φ, σ, smoothTransition.one_of_one_le le_rfl]
  have hlow : ∀ q : Space × Space, q.1 2 = 0 → q.2 = -vertical →
      framed (𝓡 3) (slabMap id) q = ⟨slabMap id q.1, !₂[0, 0, -2]⟩ := fun q h2 hv => by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (slabMap id) q.1 q.2 = _
    rw [mfderiv_eq_fderiv, hv]
    show fderiv ℝ (slabMap id) q.1 (-vertical) = _
    rw [map_neg, fderiv_slabMap_id_vertical]
    ext k
    fin_cases k <;> simp
  ext z
  constructor
  · intro hz
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨q, ⟨hq, h2, -⟩, e⟩ :=
      (hL ▸ mem_iUnion.2 ⟨i, t, rfl⟩ : K.band i t ∈ framed (𝓡 3) (slabMap id) '' planarLift S)
    refine ⟨(q.1, -vertical), ⟨hq, h2, rfl⟩, ?_⟩
    show _ = Φ i (1, t)
    refine ((hlow (q.1, -vertical) h2 rfl).trans ?_).trans (h1 i t).symm
    exact congrArg (fun p : Space => (⟨p, !₂[0, 0, -2]⟩ : TangentBundle (𝓡 3) Space))
      (congrArg TotalSpace.proj e)
  · rintro ⟨q, ⟨hq, h2, hv⟩, rfl⟩
    obtain ⟨i, t, e⟩ := mem_iUnion.1
      (hL ▸ mem_image_of_mem _ (show (q.1, vertical) ∈ planarLift S from ⟨hq, h2, rfl⟩) :
        framed (𝓡 3) (slabMap id) (q.1, vertical) ∈ K.support)
    refine mem_iUnion.2 ⟨i, t, ?_⟩
    show Φ i (1, t) = _
    refine ((h1 i t).trans ?_).trans (hlow q h2 hv).symm
    exact congrArg (fun p : Space => (⟨p, !₂[0, 0, -2]⟩ : TangentBundle (𝓡 3) Space))
      (congrArg TotalSpace.proj e)

end Canon.BHMVPlanar

end
