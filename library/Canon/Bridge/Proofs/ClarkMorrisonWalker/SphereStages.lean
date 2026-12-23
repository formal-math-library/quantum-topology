import Canon.Bridge.Proofs.ClarkMorrisonWalker.IsotopyTracks
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.IsotopyLaws

/-!
# Isotopies of links from isotopies of period one in the sphere

An isotopy in the sphere whose stages lie in space is, run in the middle third of the time, an
isotopy in space, and isotopies of links of the sphere that are isotopic with period one are
isotopic.

## Main results

* `Canon.SphereIsotopy.exists_spaceIsotopy`;
* `Knot.Link.Isotopy.isIsotopic_of_toSphereIsotopy`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Real Metric

namespace Canon.SphereIsotopy

variable {A B : SphereLink}

/-- The link that an isotopy has at a time. -/
def stageAt (f : SphereIsotopy A B) (s : ℝ) : SphereLink where
  numComponents := A.numComponents
  curve i := f.curve i s
  norm_curve i t := f.norm_curve i s t
  smooth i := (f.smooth i).comp (contDiff_const.prodMk contDiff_id)
  periodic i := f.periodic i s
  deriv_ne_zero i t := f.deriv_ne_zero i s t
  eq_imp i j t t' h := f.eq_imp i j s t t' h

variable {n : ℕ} {M M' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- An isotopy in the sphere whose stages lie in space is in the middle third of the time an
isotopy in space. -/
theorem exists_spaceIsotopy
    (g : SphereIsotopy M.toPeriodOne.toSphereLink M'.toPeriodOne.toSphereLink)
    (hoff : ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, ∃ x, g.curve i τ t = (toSphereThree x).1) :
    ∃ G : Knot.Link.Isotopy M M', G.spaceTrackIsotopy.curve = g.middle.curve := by
  have hmem : ∀ t, middleStep t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hne : ∀ i t (s : ℝ), g.curve i (middleStep t) s 3 ≠ 1 := fun i t s => by
    obtain ⟨x, hx⟩ := hoff i _ (hmem t) s
    exact hx ▸ coe_toSphereThree_three_ne_one x
  set c : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t s =>
    stereographicExtension (g.curve i (middleStep t) s) with hc
  have hback : ∀ i t s, (toSphereThree (c i t s)).1 = g.curve i (middleStep t) s := fun i t s => by
    obtain ⟨x, hx⟩ := hoff i _ (hmem t) s
    rw [hc]
    simp only [hx]
    exact congrArg (fun y => (toSphereThree y).1) (ofSphereThree_toSphereThree x)
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c i p.1 p.2 := fun i =>
    contDiff_iff_contDiffAt.2 fun p => (contDiffAt_stereographicExtension (hne i p.1 p.2)).comp p
      (f := fun p : ℝ × ℝ => g.curve i (middleStep p.1) p.2)
      ((g.smooth i).comp ((contDiff_middleStep.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt
  let stage : ℝ → Canon.Link := fun t =>
    { numComponents := n
      curve := fun i => c i t
      smooth := fun i => (hsmooth i).comp (contDiff_const.prodMk contDiff_id)
      periodic := fun i s => congrArg stereographicExtension (g.periodic i _ s)
      deriv_ne_zero := fun i s h0 => by
        refine g.deriv_ne_zero i (middleStep t) s ?_
        have he : g.curve i (middleStep t) = fun u => (toSphereThree (c i t u)).1 :=
          funext fun u => (hback i t u).symm
        have hd : DifferentiableAt ℝ (c i t) s :=
          ((hsmooth i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) s
        rw [he, show (fun u => (toSphereThree (c i t u)).1) =
          (fun x : EuclideanSpace ℝ (Fin 3) => (toSphereThree x).1) ∘ c i t from rfl,
          ← fderiv_apply_one_eq_deriv, fderiv_comp s
            (contDiff_coe_toSphereThree.differentiable (by simp) _) hd]
        simp [h0]
      eq_imp := fun i j s s' h => g.eq_imp i j (middleStep t) s s' (by
        rw [← hback, ← hback]
        exact congrArg (fun y => (toSphereThree y).1) h) }
  have hstart : ∀ t ≤ 1 / 3, Knot.Link.ofPeriodOne (stage t) (Equiv.refl _) = M := fun t ht => by
    refine Knot.Link.ext fun i s => toSphereThree_injective (Subtype.ext ?_)
    refine (hback i t ((2 * π)⁻¹ * s)).trans ?_
    rw [middleStep_of_le ht, g.start_eq i 0 le_rfl]
    show (toSphereThree (M i (2 * π * ((2 * π)⁻¹ * s)))).1 = _
    rw [mul_inv_cancel_left₀ (show 2 * π ≠ 0 by positivity)]
  have hend : ∀ t ≥ 2 / 3, ∀ i, c i t = c i 1 := fun t ht i => by
    simp only [hc, middleStep_of_ge ht, middleStep_of_ge (show (2 / 3 : ℝ) ≤ 1 by norm_num)]
  refine ⟨⟨fun t => Knot.Link.ofPeriodOne (stage t) (Equiv.refl _), fun i => ?_,
    ⟨1 / 3, by norm_num, fun t ht => hstart t ht.le⟩,
    ⟨1 / 3, by norm_num, fun t ht =>
      Knot.Link.ext fun i s => congrFun (hend t (by linarith) i) _⟩,
    ⟨g.component, fun i s => 2 * π * (g.reparam i).toFun ((2 * π)⁻¹ * s), fun i =>
      ⟨?_, fun s => ?_, fun s => ?_, fun s => ?_⟩⟩⟩, ?_⟩
  · exact Knot.Link.contMDiff_prod_iff_contDiff.2
      ((hsmooth i).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
  · exact contDiff_const.mul ((g.reparam i).smooth.comp (contDiff_const.mul contDiff_id))
  · rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
    have := (g.reparam i).deriv_pos ((2 * π)⁻¹ * s)
    positivity
  · show 2 * π * (g.reparam i).toFun ((2 * π)⁻¹ * (s + 2 * π)) =
      2 * π * (g.reparam i).toFun ((2 * π)⁻¹ * s) + 2 * π
    rw [mul_add, inv_mul_cancel₀ (show 2 * π ≠ 0 by positivity), (g.reparam i).map_add_one,
      mul_add, mul_one]
  · refine toSphereThree_injective (Subtype.ext ?_)
    refine (hback i 1 ((2 * π)⁻¹ * s)).trans ?_
    rw [middleStep_of_ge (show (2 / 3 : ℝ) ≤ 1 by norm_num), g.final_eq i 1 _ le_rfl]
    rfl
  · funext i τ t
    refine (Knot.Link.Isotopy.spaceTrackIsotopy_curve _ i τ t).trans ?_
    refine (hback i τ ((2 * π)⁻¹ * (2 * π * t))).trans ?_
    rw [inv_mul_cancel_left₀ (show 2 * π ≠ 0 by positivity)]
    rfl

end Canon.SphereIsotopy

namespace Knot.Link.Isotopy

open Canon.SphereIsotopy

variable {n : ℕ} {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- An isotopy of links is determined by its stages. -/
theorem ext_toFun {f g : Isotopy L L'} (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- An isotopy read with period one and back is the isotopy. -/
theorem toSphereIsotopy_curve_inv_mul (f : Isotopy L L') (i : Fin n) (τ t : ℝ) :
    f.toSphereIsotopy.curve i τ ((2 * π)⁻¹ * t) = (f.toFun τ i t : EuclideanSpace ℝ (Fin 4)) := by
  show (f.toFun τ i (2 * π * ((2 * π)⁻¹ * t)) : EuclideanSpace ℝ (Fin 4)) = _
  rw [mul_inv_cancel_left₀ (show 2 * π ≠ 0 by positivity)]

/-- Isotopies that are isotopic with period one are isotopic. -/
theorem isIsotopic_of_toSphereIsotopy {f g : Isotopy L L'}
    (h : f.toSphereIsotopy.IsIsotopic g.toSphereIsotopy) : f.IsIsotopic g := by
  obtain ⟨F, h0, h1, -, hs⟩ := h
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set a : ℝ → ℝ := fun u => smoothTransition (3 * u) * smoothTransition (3 * (1 - u)) with ha
  have ha0 : ∀ u, 0 ≤ a u ∧ a u ≤ 1 := fun u =>
    ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)⟩
  have hcase : ∀ u, a u = 1 ∨ F (middleStep u) = f.toSphereIsotopy ∨
      F (middleStep u) = g.toSphereIsotopy := fun u => by
    rcases le_or_gt u (1 / 3) with hu | hu
    · exact Or.inr (Or.inl (by rw [middleStep_of_le hu, h0]))
    rcases le_or_gt (2 / 3) u with hu' | hu'
    · exact Or.inr (Or.inr (by rw [middleStep_of_ge hu', h1]))
    · exact Or.inl (by rw [ha]; simp [smoothTransition.one_of_one_le (show 1 ≤ 3 * u by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ 3 * (1 - u) by linarith)])
  set τ : ℝ → ℝ → ℝ := fun u t => (1 - a u) * t + a u * middleStep t with hτ
  let Φ : ℝ → ℝ → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n := fun u t =>
    ofSphereLink ((F (middleStep u)).stageAt (τ u t))
  have hval : ∀ u t i s, (Φ u t i s : EuclideanSpace ℝ (Fin 4)) =
      (F (middleStep u)).curve i (τ u t) ((2 * π)⁻¹ * s) := fun _ _ _ _ => rfl
  have hstart : ∀ u, ∃ ε > 0, ∀ t < ε, Φ u t = L := fun u => by
    obtain ⟨εf, hεf, hf⟩ := f.start'
    obtain ⟨εg, hεg, hg⟩ := g.start'
    refine ⟨min (min εf εg) (1 / 3), by positivity, fun t ht => ?_⟩
    simp only [lt_min_iff] at ht
    have hlt : τ u t = 0 ∧ a u = 1 ∨ τ u t < εf ∧ τ u t < εg := by
      by_cases hau : a u = 1
      · exact Or.inl ⟨by simp only [hτ, hau, middleStep_of_le ht.2.le]; ring, hau⟩
      · have h1a : 0 < 1 - a u := sub_pos.2 (lt_of_le_of_ne (ha0 u).2 hau)
        refine Or.inr ⟨?_, ?_⟩ <;> simp only [hτ, middleStep_of_le ht.2.le, mul_zero, add_zero] <;>
          nlinarith [ha0 u]
    refine Link.ext fun i s => Subtype.ext ?_
    have hA : (F (middleStep u)).curve i 0 ((2 * π)⁻¹ * s) =
        (L i s : EuclideanSpace ℝ (Fin 4)) := by
      rw [(F _).start_eq i 0 le_rfl]
      show (L i (2 * π * ((2 * π)⁻¹ * s)) : EuclideanSpace ℝ (Fin 4)) = _
      rw [mul_inv_cancel_left₀ (show 2 * π ≠ 0 by positivity)]
    rw [hval]
    rcases hlt with ⟨hz, -⟩ | ⟨hlf, hlg⟩
    · rw [hz, hA]
    rcases le_or_gt (τ u t) 0 with hz | hz
    · rw [(F _).start_eq i _ hz, ← (F (middleStep u)).start_eq i 0 le_rfl, hA]
    rcases hcase u with hau | hF | hF
    · exfalso
      simp only [hτ, hau, middleStep_of_le ht.2.le] at hz
      linarith
    · rw [hF, toSphereIsotopy_curve_inv_mul, hf _ hlf]
    · rw [hF, toSphereIsotopy_curve_inv_mul, hg _ hlg]
  have hone : ∀ u, τ u 1 = 1 := fun u => by
    simp only [hτ, middleStep_of_ge (show (2 / 3 : ℝ) ≤ 1 by norm_num)]; ring
  have hfinish : ∀ u, ∃ ε > 0, ∀ t > 1 - ε, Φ u t = Φ u 1 := fun u => by
    obtain ⟨εf, hεf, hf⟩ := f.finish'
    obtain ⟨εg, hεg, hg⟩ := g.finish'
    refine ⟨min (min εf εg) (1 / 3), by positivity, fun t ht => ?_⟩
    have := min_le_left (min εf εg) (1 / 3)
    have := min_le_right (min εf εg) (1 / 3)
    have := min_le_left εf εg
    have := min_le_right εf εg
    have hm : middleStep t = 1 := middleStep_of_ge (by linarith)
    have hlo : τ u t ≥ 1 ∨ t ≤ τ u t := by
      simp only [hτ, hm]
      rcases le_or_gt 1 t with h | h
      · exact Or.inl (by nlinarith [ha0 u])
      · exact Or.inr (by nlinarith [ha0 u])
    refine Link.ext fun i s => Subtype.ext ?_
    rw [hval, hval]
    rcases le_or_gt 1 (τ u t) with hz | hz
    · rw [hone, (F _).final_eq i _ _ hz, (F _).final_eq i 1 _ le_rfl]
    have htτ : t ≤ τ u t := hlo.resolve_left (not_le.2 hz)
    rcases hcase u with hau | hF | hF
    · exfalso
      simp only [hτ, hau, hm] at hz
      linarith
    · rw [hF, hone, toSphereIsotopy_curve_inv_mul, toSphereIsotopy_curve_inv_mul,
        hf _ (by linarith)]
    · rw [hF, hone, toSphereIsotopy_curve_inv_mul, toSphereIsotopy_curve_inv_mul,
        hg _ (by linarith)]
  have hτs : ContDiff ℝ ∞ fun p : ℝ × ℝ => τ p.1 p.2 := by
    have has : ContDiff ℝ ∞ a := (smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_id)).mul
        (smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
    exact ((contDiff_const.sub (has.comp contDiff_fst)).mul contDiff_snd).add
      ((has.comp contDiff_fst).mul (contDiff_middleStep.comp contDiff_snd))
  have hsm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) (𝓡 3) ∞
      fun p : ℝ × ℝ × ℝ => Φ p.1 p.2.1 i p.2.2 := fun i => by
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        fun p : ℝ × ℝ × ℝ => (middleStep p.1, τ p.1 p.2.1, (2 * π)⁻¹ * p.2.2) := by
      have hid : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          fun p : ℝ × ℝ × ℝ => p :=
        contMDiff_fst.prodMk_space ((contMDiff_fst.comp contMDiff_snd).prodMk_space
          (contMDiff_snd.comp contMDiff_snd))
      exact (contMDiff_iff_contDiff.2 ((contDiff_middleStep.comp contDiff_fst).prodMk
        ((hτs.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
          (contDiff_const.mul (contDiff_snd.comp contDiff_snd))))).comp hid
    exact ((contMDiff_iff_contDiff.2 (hs i)).comp h2).codRestrict_sphere _
  let G : ℝ → Isotopy L L' := fun u =>
    { toFun := Φ u
      contMDiff' := fun i => (hsm i).comp
        (contMDiff_const.prodMk (contMDiff_fst.prodMk contMDiff_snd))
      start' := hstart u
      finish' := hfinish u
      isReparametrization' := ⟨(F (middleStep u)).component,
        fun i s => 2 * π * ((F (middleStep u)).reparam i).toFun ((2 * π)⁻¹ * s), fun i =>
          ⟨contDiff_const.mul (((F (middleStep u)).reparam i).smooth.comp
              (contDiff_const.mul contDiff_id)), fun s => by
            rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
            have := ((F (middleStep u)).reparam i).deriv_pos ((2 * π)⁻¹ * s)
            positivity, fun s => by
            dsimp only
            rw [mul_add, inv_mul_cancel₀ (show 2 * π ≠ 0 by positivity),
              ((F (middleStep u)).reparam i).map_add_one, mul_add, mul_one], fun s =>
            Subtype.ext (by
              show (F (middleStep u)).curve i (τ u 1) _ = _
              rw [hone, (F _).final_eq i 1 _ le_rfl]
              rfl)⟩⟩ }
  refine ⟨G, ext_toFun (funext fun t => ?_), ext_toFun (funext fun t => ?_), hsm⟩
  · refine Link.ext fun i s => Subtype.ext ?_
    rw [show (G 0).toFun t i s = Φ 0 t i s from rfl, hval, middleStep_of_le (by norm_num), h0,
      toSphereIsotopy_curve_inv_mul]
    simp [hτ, ha, smoothTransition.zero_of_nonpos]
  · refine Link.ext fun i s => Subtype.ext ?_
    rw [show (G 1).toFun t i s = Φ 1 t i s from rfl, hval, middleStep_of_ge (by norm_num), h1,
      toSphereIsotopy_curve_inv_mul]
    simp [hτ, ha, smoothTransition.zero_of_nonpos]

end Knot.Link.Isotopy

end
