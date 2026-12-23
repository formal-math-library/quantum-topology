/-
A loop of a flat link that bounds a free disc.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarMove
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies
import Canon.Other.Proofs.Lemmas.Skein.Spin.EmbeddingSign
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# A free loop over coordinates of space

In an oriented three-manifold let a link be planar over coordinates of space along a closed set
and a loop, and let every point of the set be joined within it to points arbitrarily far out.  The
set has no point inside the loop, so the loop is a trivial circle and gives one loop value.

## Main results

* `Canon.Skein.BoxAlgebra.mk_eq_smul_of_planarOver_circle`
* `Canon.Skein.BoxAlgebra.IsPlanarOver.mk_eq_smul_of_loop`
-/

noncomputable section

open Set Function Filter Bundle Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M} {L L₀ : FramedLink I M} {P : Set (ℝ × ℝ)}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- The factor by which the plane is shrunk onto the disc of radius `ρ`, the circle of radius one
half going to the unit circle. -/
def shrinkFactor (ρ : ℝ) (q : Space) : ℝ :=
  ρ / √(q 0 ^ 2 + q 1 ^ 2 + (ρ ^ 2 - 1) / 4)

/-- Space shrunk onto the column over the disc of radius `ρ`, heights unchanged. -/
def toColumn (ρ : ℝ) (q : Space) : Space :=
  !₂[shrinkFactor ρ q * q 0, shrinkFactor ρ q * q 1, q 2]

section Column

variable {ρ : ℝ} (hρ : 1 < ρ)
include hρ

lemma shrink_radicand_pos (q : Space) : 0 < q 0 ^ 2 + q 1 ^ 2 + (ρ ^ 2 - 1) / 4 := by
  have : 0 < ρ ^ 2 - 1 := by nlinarith
  positivity

lemma shrinkFactor_pos (q : Space) : 0 < shrinkFactor ρ q :=
  div_pos (by linarith) (Real.sqrt_pos.2 (shrink_radicand_pos hρ q))

/-- The shrink factor squared. -/
lemma shrinkFactor_sq (q : Space) :
    shrinkFactor ρ q ^ 2 * (q 0 ^ 2 + q 1 ^ 2 + (ρ ^ 2 - 1) / 4) = ρ ^ 2 := by
  rw [shrinkFactor, div_pow, Real.sq_sqrt (shrink_radicand_pos hρ q).le,
    div_mul_cancel₀ _ (shrink_radicand_pos hρ q).ne']

lemma contDiff_toColumn : ContDiff ℝ ∞ (toColumn ρ) := by
  have hc := fun k : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff (n := ∞)
  have hs : ContDiff ℝ ∞ (shrinkFactor ρ) :=
    contDiff_const.div ((((hc 0).pow 2).add ((hc 1).pow 2)).add contDiff_const |>.sqrt
      fun q => (shrink_radicand_pos hρ q).ne') fun q =>
        (Real.sqrt_pos.2 (shrink_radicand_pos hρ q)).ne'
  refine contDiff_piLp' 2 fun k => ?_
  fin_cases k
  exacts [hs.mul (hc 0), hs.mul (hc 1), hc 2]

lemma toColumn_radicand (q : Space) :
    ρ ^ 2 - (toColumn ρ q 0 ^ 2 + toColumn ρ q 1 ^ 2) =
      shrinkFactor ρ q ^ 2 * ((ρ ^ 2 - 1) / 4) := by
  simp [toColumn]
  linear_combination -(shrinkFactor_sq hρ q)

/-- The column map has a smooth left inverse near each of its values. -/
lemma injective_fderiv_toColumn (q : Space) : Injective (fderiv ℝ (toColumn ρ) q) := by
  let u : Space → Space := fun v =>
    !₂[√((ρ ^ 2 - 1) / 4) / √(ρ ^ 2 - (v 0 ^ 2 + v 1 ^ 2)) * v 0,
      √((ρ ^ 2 - 1) / 4) / √(ρ ^ 2 - (v 0 ^ 2 + v 1 ^ 2)) * v 1, v 2]
  have hd : 0 < (ρ ^ 2 - 1) / 4 := by nlinarith
  have hu : u ∘ toColumn ρ = id := funext fun x => by
    have h := toColumn_radicand hρ x
    have hs := shrinkFactor_pos hρ x
    have e : √((ρ ^ 2 - 1) / 4) / √(ρ ^ 2 - (toColumn ρ x 0 ^ 2 + toColumn ρ x 1 ^ 2)) =
        (shrinkFactor ρ x)⁻¹ := by
      rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le,
        div_mul_eq_div_div_swap, div_self (Real.sqrt_pos.2 hd).ne', one_div]
    show u (toColumn ρ x) = x
    simp only [u, e]
    ext k
    fin_cases k <;> simp [toColumn, inv_mul_cancel_left₀ hs.ne']
  have hpos : 0 < ρ ^ 2 - (toColumn ρ q 0 ^ 2 + toColumn ρ q 1 ^ 2) := by
    rw [toColumn_radicand hρ q]
    exact mul_pos (pow_pos (shrinkFactor_pos hρ q) 2) hd
  have hdu : DifferentiableAt ℝ u (toColumn ρ q) := by
    have hc := fun k : Fin 3 =>
      ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff (n := ∞)).contDiffAt (x := toColumn ρ q)
    have hf : ContDiffAt ℝ ∞ (fun v : Space =>
        √((ρ ^ 2 - 1) / 4) / √(ρ ^ 2 - (v 0 ^ 2 + v 1 ^ 2))) (toColumn ρ q) :=
      contDiffAt_const.div ((contDiffAt_const.sub (((hc 0).pow 2).add ((hc 1).pow 2))).sqrt hpos.ne')
        (Real.sqrt_pos.2 hpos).ne'
    refine ContDiffAt.differentiableAt (n := ∞) ?_ (by simp)
    refine contDiffAt_piLp' 2 fun k => ?_
    fin_cases k
    exacts [hf.mul (hc 0), hf.mul (hc 1), hc 2]
  have := fderiv_comp q hdu ((contDiff_toColumn hρ).differentiable (by simp) q)
  rw [hu, fderiv_id] at this
  exact LeftInverse.injective (g := fderiv ℝ u (toColumn ρ q)) fun v =>
    (DFunLike.congr_fun this v).symm

lemma injective_toColumn : Injective (toColumn ρ) := fun p q h => by
  have h0 : ∀ k : Fin 3, toColumn ρ p k = toColumn ρ q k := fun k => by rw [h]
  have hp := toColumn_radicand hρ p
  rw [h, toColumn_radicand hρ q] at hp
  have hs : shrinkFactor ρ q = shrinkFactor ρ p := by
    have := mul_right_cancel₀ (show (ρ ^ 2 - 1) / 4 ≠ 0 by
      have : 0 < ρ ^ 2 - 1 := by nlinarith
      positivity) hp
    exact (pow_left_inj₀ (shrinkFactor_pos hρ q).le (shrinkFactor_pos hρ p).le two_ne_zero).1
      this
  have e0 : shrinkFactor ρ p * p 0 = shrinkFactor ρ q * q 0 := by simpa [toColumn] using h0 0
  have e1 : shrinkFactor ρ p * p 1 = shrinkFactor ρ q * q 1 := by simpa [toColumn] using h0 1
  rw [hs] at e0 e1
  ext k
  fin_cases k
  exacts [mul_left_cancel₀ (shrinkFactor_pos hρ p).ne' e0,
    mul_left_cancel₀ (shrinkFactor_pos hρ p).ne' e1, by simpa [toColumn] using h0 2]

/-- The column map keeps vertical vectors. -/
lemma tangentMap_toColumn_vertical (q : Space) :
    tangentMap (𝓡 3) (𝓡 3) (toColumn ρ) (⟨q, vertical⟩ : TangentBundle (𝓡 3) Space) =
      ⟨toColumn ρ q, vertical⟩ := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show (mfderiv (𝓡 3) (𝓡 3) (toColumn ρ) q vertical : Space) = vertical
  rw [mfderiv_eq_fderiv]
  have h1 : HasDerivAt (fun t : ℝ => q + t • vertical) vertical 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add q
  have h2 := ((contDiff_toColumn hρ).differentiable (by simp)
    (q + (0 : ℝ) • vertical)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 : (fun t : ℝ => toColumn ρ (q + t • vertical)) =
      fun t => toColumn ρ q + t • vertical := by
    funext t
    ext k
    fin_cases k <;> simp [toColumn, shrinkFactor, vertical]
  have h4 : HasDerivAt (fun t : ℝ => toColumn ρ q + t • vertical) vertical 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add (toColumn ρ q)
  rw [zero_smul, add_zero, comp_def, h3] at h2
  exact h2.unique h4

/-- The points of the plane that go to the unit circle are those of radius one half. -/
lemma toColumn_sq_eq_one_iff (q : Space) :
    toColumn ρ q 0 ^ 2 + toColumn ρ q 1 ^ 2 = 1 ↔ q 0 ^ 2 + q 1 ^ 2 = 1 / 4 := by
  have h := shrinkFactor_sq hρ q
  have hd : 0 < ρ ^ 2 - 1 := by nlinarith
  have hs := pow_pos (shrinkFactor_pos hρ q) 2
  have e : toColumn ρ q 0 ^ 2 + toColumn ρ q 1 ^ 2 =
      shrinkFactor ρ q ^ 2 * (q 0 ^ 2 + q 1 ^ 2) := by simp [toColumn]; ring
  rw [e]
  constructor <;> intro h1
  · nlinarith
  · rw [h1] at h ⊢
    nlinarith

lemma toColumn_sq_lt (q : Space) : toColumn ρ q 0 ^ 2 + toColumn ρ q 1 ^ 2 < ρ ^ 2 := by
  have := toColumn_radicand hρ q
  have : 0 < shrinkFactor ρ q ^ 2 * ((ρ ^ 2 - 1) / 4) :=
    mul_pos (pow_pos (shrinkFactor_pos hρ q) 2) (by nlinarith)
  linarith

end Column

/-- A flat circle of radius one over coordinates of space, the rest having no point over a
larger disc, gives one loop value. -/
theorem mk_eq_smul_of_planarOver_circle (hE : finrank ℝ E = 3) (hφ : IsPositiveEmbedding o φ)
    {ρ : ℝ} (hρ : 1 < ρ) (hP : ∀ w ∈ P, ρ ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2)
    (hL : IsPlanarOver φ L (P ∪ {w | w.1 ^ 2 + w.2 ^ 2 = 1})) (hL₀ : IsPlanarOver φ L₀ P)
    (hout : {z ∈ L.support | z.proj ∉ range φ} = {z ∈ L₀.support | z.proj ∉ range φ}) :
    SkeinModule.mk o R A L = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • SkeinModule.mk o R A L₀ := by
  have hsm : ContMDiff (𝓡 3) I ∞ (φ ∘ toColumn ρ) :=
    hφ.2.1.comp (contDiff_toColumn hρ).contMDiff
  have hinj : Injective (φ ∘ toColumn ρ) := hφ.1.injective.comp (injective_toColumn hρ)
  have himm : ∀ p, Injective (mfderiv (𝓡 3) I (φ ∘ toColumn ρ) p) := fun p => by
    rw [mfderiv_comp p (hφ.2.1.mdifferentiableAt (by simp))
      ((contDiff_toColumn hρ).contMDiff.mdifferentiableAt (by simp))]
    refine (hφ.bijective_mfderiv _).1.comp ?_
    rw [mfderiv_eq_fderiv]
    exact injective_fderiv_toColumn hρ p
  have hpiece : ∀ q, tangentMap (𝓡 3) I (φ ∘ toColumn ρ)
      (⟨q, vertical⟩ : TangentBundle (𝓡 3) Space) = framed I φ (toColumn ρ q, vertical) := fun q => by
    rw [tangentMap_comp (hφ.2.1.mdifferentiable (by simp))
      ((contDiff_toColumn hρ).contMDiff.mdifferentiable (by simp)), comp_apply,
      tangentMap_toColumn_vertical hρ]
    rfl
  have hagree : AgreesWith (φ ∘ toColumn ρ) L₀.support unknotModel L := by
    refine ⟨Set.disjoint_left.2 ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ ⟨q, -, hq⟩
      obtain ⟨_, hw, rfl⟩ := hL₀.subset ⟨hz, ⟨_, hq⟩⟩
      obtain ⟨w, hwP, rfl⟩ := mem_planarLift_iff.1 hw
      have e : toColumn ρ q = flatPt w := hφ.1.injective hq
      have h := toColumn_sq_lt hρ q
      rw [e] at h
      have := hP w hwP
      simp [flatPt, Encircling.graphPt] at h
      linarith
    · have hcirc : framed I φ '' planarLift {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 = 1} =
          localPiece (φ ∘ toColumn ρ) unknotModel := by
        ext z
        constructor
        · rintro ⟨_, hlift, rfl⟩
          obtain ⟨w, hw', rfl⟩ := mem_planarLift_iff.1 hlift
          change w.1 ^ 2 + w.2 ^ 2 = 1 at hw'
          let q : Space := !₂[w.1 / 2, w.2 / 2, 0]
          have hq : q 0 ^ 2 + q 1 ^ 2 = 1 / 4 := by simp [q]; linarith
          have hs : shrinkFactor ρ q = 2 := by
            have h := shrinkFactor_sq hρ q
            rw [hq] at h
            have : shrinkFactor ρ q ^ 2 = 2 ^ 2 := by
              refine mul_right_cancel₀ (show ρ ^ 2 ≠ 0 by positivity) ?_
              linear_combination 4 * h
            exact (pow_left_inj₀ (shrinkFactor_pos hρ q).le two_pos.le two_ne_zero).1 this
          refine ⟨q, ⟨⟨hq, by simp [q]⟩, fun k => ?_⟩, ?_⟩
          · fin_cases k <;> simp [q, abs_lt] <;> constructor <;> nlinarith
          · refine (hpiece q).trans (congrArg (fun x => framed I φ (x, vertical)) ?_)
            ext k
            fin_cases k <;> simp [toColumn, hs, q, flatPt, Encircling.graphPt] <;> ring
        · rintro ⟨q, ⟨⟨hq, hq2⟩, -⟩, rfl⟩
          refine ⟨(toColumn ρ q, vertical), ⟨?_, by simp [toColumn, hq2], rfl⟩, (hpiece q).symm⟩
          exact (toColumn_sq_eq_one_iff hρ q).2 hq
      rw [← hcirc]
      ext z
      by_cases hr : z.proj ∈ range φ
      · have h1 := Set.ext_iff.1 hL z
        have h0 := Set.ext_iff.1 hL₀ z
        simp only [mem_ofPred_eq, hr, and_true] at h1 h0
        rw [mem_union, h1, h0]
        simp only [mem_image, mem_planarLift_iff, mem_union]
        constructor
        · rintro ⟨_, ⟨w, hw | hw, rfl⟩, rfl⟩
          exacts [.inl ⟨_, ⟨w, hw, rfl⟩, rfl⟩, .inr ⟨_, ⟨w, hw, rfl⟩, rfl⟩]
        · rintro (⟨_, ⟨w, hw, rfl⟩, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
          exacts [⟨_, ⟨w, .inl hw, rfl⟩, rfl⟩, ⟨_, ⟨w, .inr hw, rfl⟩, rfl⟩]
      · have h1 := Set.ext_iff.1 hout z
        simp only [mem_ofPred_eq, hr, not_false_iff, and_true] at h1
        rw [mem_union, h1]
        refine ⟨.inl, ?_⟩
        rintro (h | ⟨q, -, rfl⟩)
        exacts [h, absurd (mem_range_self _) hr]
  rcases isPositiveEmbedding_or_mirror (o := o) hE hsm hinj himm with hp | hp
  · exact SkeinModule.mk_trivialCircleExtension ⟨_, hp, hagree⟩
  · refine SkeinModule.mk_trivialCircleExtension ⟨_, hp, ?_⟩
    have hv : mirror vertical = vertical := by ext i; fin_cases i <;> simp [vertical]
    have himg : (φ ∘ toColumn ρ ∘ mirror) '' modelBox = (φ ∘ toColumn ρ) '' modelBox := by
      conv_lhs => rw [← comp_assoc, image_comp, ← mirror_preimage_modelBox,
        image_preimage_eq _ mirror.surjective]
    have hu : mirror '' unknotModel = unknotModel := by
      have h2 : ∀ p : Space, mirror (mirror p) = p := fun p => by
        ext i; fin_cases i <;> simp [mirror_apply_o]
      have h3 : ∀ p ∈ unknotModel, mirror p ∈ unknotModel := fun p hp => by
        simp only [unknotModel, mem_ofPred_eq, mirror_apply_o] at hp ⊢
        simpa [add_comm] using hp
      exact Subset.antisymm (image_subset_iff.2 h3) fun p hp => ⟨mirror p, h3 p hp, h2 p⟩
    refine ⟨himg ▸ hagree.1, ?_⟩
    rw [localPiece_comp hsm mirror hv mirror_preimage_modelBox, hu]
    exact hagree.2

variable [T2Space M]

/-- A connected set off the unit circle that reaches out arbitrarily far lies outside the disc. -/
lemma one_lt_norm_of_isPreconnected {S : Set ℂ} (hS : IsPreconnected S)
    (hoff : ∀ v ∈ S, ‖v‖ ≠ 1) {v : ℂ} (hv : v ∈ S) {u : ℂ} (hu : u ∈ S) (h : 1 < ‖u‖) :
    1 < ‖v‖ := by
  by_contra hle
  obtain ⟨x, hx, e⟩ := hS.intermediate_value hv hu continuous_norm.continuousOn
    (⟨not_lt.1 hle, h.le⟩ : (1 : ℝ) ∈ Icc ‖v‖ ‖u‖)
  exact hoff x hx e

/-- **A free loop.** If a link is planar over coordinates of space along a closed set and a loop
missing it, and no point of the set lies in a bounded component of the complement of the loop,
then its class is one loop value times that of the link without the loop. -/
theorem IsPlanarOver.mk_eq_smul_of_loop (hE : finrank ℝ E = 3) (hφ : IsPositiveEmbedding o φ)
    {c : ℝ → ℂ} (hc : PlaneCurves.IsLoop c) (hP : IsClosed P)
    (hdis : ∀ t, Complex.equivRealProdCLM (c t) ∉ P)
    (hfar : ∀ w ∈ P, ¬ Bornology.IsBounded
      (connectedComponentIn (range c)ᶜ (Complex.equivRealProdCLM.symm w)))
    (hL : IsPlanarOver φ L (P ∪ range fun t => Complex.equivRealProdCLM (c t)))
    (hL₀ : IsPlanarOver φ L₀ P)
    (hout : {z ∈ L.support | z.proj ∉ range φ} = {z ∈ L₀.support | z.proj ∉ range φ}) :
    SkeinModule.mk o R A L = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • SkeinModule.mk o R A L₀ := by
  obtain ⟨T, ⟨K, hK, hfix⟩, hT⟩ := hc.exists_motion_image_sphere
  have hfix' : ∀ s, ∀ x ∉ K, T.symm.toFun s x = x := fun s x hx => by
    show T.invFun s x = x
    conv_lhs => rw [← hfix s x hx]
    exact T.left_inv s x
  obtain ⟨L', hiso, hL', hout'⟩ := hL.exists_isIsotopic_motion hφ T.symm hK hfix'
  obtain ⟨L₀', hiso₀, hL₀', hout₀'⟩ := hL₀.exists_isIsotopic_motion hφ T.symm hK hfix'
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, SkeinModule.mk_eq_mk_of_isIsotopic hiso₀]
  let e := Complex.equivRealProdCLM
  let f : ℂ → ℂ := T.symm.toFun 1
  have hfc : Continuous f := (T.symm.contMDiff_toFun_apply 1).continuous
  have hleft : ∀ z, T.toFun 1 (f z) = z := T.right_inv 1
  have hcirc : moveSet f (range fun t => e (c t)) = {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 = 1} := by
    have h1 : f '' range c = Metric.sphere 0 1 := by
      rw [← hT, image_image]
      exact (image_congr fun w _ => T.left_inv 1 w).trans (image_id' _)
    rw [moveSet, ← range_comp]
    show range (fun t => e (f (e.symm (e (c t))))) = _
    rw [show (fun t => e (f (e.symm (e (c t))))) = e ∘ f ∘ c from funext fun t => by simp,
      range_comp, range_comp, h1]
    ext w
    rw [e.image_eq_preimage_symm, mem_preimage, mem_sphere_zero_iff_norm, mem_ofPred_eq,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm, Complex.normSq_apply]
    simp [e, sq]
  -- the moved set lies outside the disc
  have hone : ∀ w ∈ moveSet f P, 1 < ‖e.symm w‖ := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    set S := connectedComponentIn (range c)ᶜ (e.symm w)
    obtain ⟨v, hvS, hv⟩ : ∃ v ∈ S, max r 1 < ‖v‖ := by
      by_contra hn
      push Not at hn
      exact hfar w hw (Metric.isBounded_closedBall.subset fun v hv =>
        mem_closedBall_zero_iff.2 (hn v hv))
    have hvf : f v = v := hfix' 1 _ fun h => by
      have := mem_closedBall_zero_iff.1 (hr h)
      linarith [le_max_left r 1]
    have hoff : ∀ x ∈ f '' S, ‖x‖ ≠ 1 := by
      rintro _ ⟨z, hz, rfl⟩ h1
      have : f z ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 h1
      have h2 := mem_image_of_mem (T.toFun 1) this
      rw [hT, hleft] at h2
      exact connectedComponentIn_subset _ _ hz h2
    have hwS : e.symm w ∈ S := mem_connectedComponentIn fun ⟨t, ht⟩ =>
      hdis t (by rw [show e (c t) = w by simp [ht, e]]; exact hw)
    show 1 < ‖e.symm (e (f (e.symm w)))‖
    rw [e.symm_apply_apply]
    refine one_lt_norm_of_isPreconnected
      (isPreconnected_connectedComponentIn.image _ hfc.continuousOn)
      hoff ⟨_, hwS, rfl⟩ ⟨v, hvS, rfl⟩ ?_
    show 1 < ‖f v‖
    rw [hvf]
    linarith [le_max_right r 1]
  have hPc : IsClosed (moveSet f P) := by
    let Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := e.symm.toHomeomorph.trans
      ((Homeomorph.mk ⟨f, T.toFun 1, hleft, T.left_inv 1⟩ hfc
        (T.contMDiff_toFun_apply 1).continuous).trans e.toHomeomorph)
    exact Φ.isClosed_image.2 hP
  -- a larger disc is free
  obtain ⟨ρ, hρ, hρP⟩ : ∃ ρ : ℝ, 1 < ρ ∧ ∀ w ∈ moveSet f P, ρ ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 := by
    have hn : ∀ w : ℝ × ℝ, ‖e.symm w‖ ^ 2 = w.1 ^ 2 + w.2 ^ 2 := fun w => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [e, sq]
    obtain ⟨d, hd, hdP⟩ : ∃ d : ℝ, 1 < d ∧
        ∀ w ∈ moveSet f P ∩ e '' Metric.closedBall 0 2, d ≤ ‖e.symm w‖ :=
      (((isCompact_closedBall (0 : ℂ) 2).image e.continuous).inter_left hPc).exists_forall_le'
        (e.symm.continuous.norm.continuousOn) fun w hw => hone w hw.1
    refine ⟨min d 2, lt_min hd one_lt_two, fun w hw => ?_⟩
    rw [← hn]
    refine pow_le_pow_left₀ (le_min (by linarith) two_pos.le) ?_ 2
    by_cases h2 : ‖e.symm w‖ ≤ 2
    · exact (min_le_left _ _).trans
        (hdP w ⟨hw, _, mem_closedBall_zero_iff.2 h2, e.apply_symm_apply w⟩)
    · exact (min_le_right _ _).trans (not_le.1 h2).le
  refine mk_eq_smul_of_planarOver_circle hE hφ hρ hρP ?_ hL₀' ?_
  · rwa [moveSet, image_union, ← moveSet, ← moveSet, hcirc] at hL'
  · rw [hout', hout, hout₀']

end Canon.Skein.BoxAlgebra

end
