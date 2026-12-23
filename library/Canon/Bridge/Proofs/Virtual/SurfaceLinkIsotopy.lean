/-
Isotopy of links in thickened surfaces in the two parts of the library.
-/
import Canon.Bridge.Proofs.Virtual.SurfaceLinkGauss
import Canon.Bridge.Proofs.Virtual.SurfaceLinkModel
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Virtual.CollarRigidity
import Canon.Other.Proofs.Lemmas.Knot.Virtual.GeneralPosition

/-!
# Isotopy of links in thickened surfaces in the two parts of the library

An isotopy in `S × [0, 1]` between links in the interior may touch the two boundary surfaces at
intermediate times; pushed towards the middle level it stays inside and is an isotopy of the other
part of the library.  In the other direction a renumbering and an orientation preserving change of the
parameters are absorbed by a relabelling and a straight segment of changes of parameter.

## Main results

* `Virtual.SurfaceLink.IsModelledBy.exists_isIsotopic`: an isotopy goes to one of models.
* `Virtual.SurfaceLink.IsModelledBy.exists_isIsotopic_models`: an isotopy of a model comes from
  one of the link.
* `Virtual.SurfaceLink.IsIsotopic.isIsomorphic_models`: models of isotopic links are isomorphic.
* `Virtual.SurfaceLink.exists_isIsotopic_hasGaussDiagram`: every link is isotopic to one with a
  regular projection, which has a Gauss diagram.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Virtual

/-- A curve in a product with an interval stands still exactly when its projection and its height
do, the height being read through a map with injective differential. -/
theorem mfderiv_prodMk_apply_eq_zero_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H G : Type*} [TopologicalSpace H]
    [TopologicalSpace G] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
    {p : ℝ → M} {q : ℝ → N} {g : N → ℝ} {t : ℝ} (hp : MDifferentiableAt 𝓘(ℝ) I p t)
    (hq : MDifferentiableAt 𝓘(ℝ) J q t) (hg : MDifferentiableAt J 𝓘(ℝ) g (q t))
    (hinj : Injective (mfderiv J 𝓘(ℝ) g (q t))) :
    mfderiv 𝓘(ℝ) (I.prod J) (fun u => (p u, q u)) t (1 : ℝ) = 0 ↔
      mfderiv 𝓘(ℝ) I p t (1 : ℝ) = 0 ∧ deriv (g ∘ q) t = 0 := by
  have hd : deriv (g ∘ q) t =
      (mfderiv J 𝓘(ℝ) g (q t) (mfderiv 𝓘(ℝ) J q t (1 : ℝ)) : ℝ) := by
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
    exact congrArg (fun A => A (1 : ℝ)) (mfderiv_comp t hg hq)
  have e : mfderiv 𝓘(ℝ) (I.prod J) (fun u => (p u, q u)) t (1 : ℝ) =
      ((mfderiv 𝓘(ℝ) I p t (1 : ℝ), mfderiv 𝓘(ℝ) J q t (1 : ℝ)) : E × F) := by
    rw [MDifferentiableAt.mfderiv_prod hp hq]
    rfl
  constructor
  · intro h
    have h' := e.symm.trans h
    refine ⟨(congrArg Prod.fst h' :), hd.trans ?_⟩
    rw [show mfderiv 𝓘(ℝ) J q t (1 : ℝ) = 0 from (congrArg Prod.snd h' :)]
    exact map_zero _
  · rintro ⟨h1, h2⟩
    refine e.trans (Prod.ext h1 (hinj ?_))
    exact (hd.symm.trans h2).trans (map_zero _).symm

/-- The inclusion of the open interval of heights has injective differential. -/
theorem injective_mfderiv_val_openUnitInterval (z : Canon.openUnitInterval) :
    Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : Canon.openUnitInterval → ℝ) z) := by
  rw [Manifold.mfderiv_opens_subtype_val]
  exact fun a b h => h

/-- The straight segment from the identity to a change of parameter of the circle. -/
def reparamSegment (r : Canon.CircleReparam) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    Canon.CircleReparam where
  toFun t := (1 - a) * t + a * r.toFun t
  smooth := (contDiff_const.mul contDiff_id).add (contDiff_const.mul r.smooth)
  deriv_pos t := by
    have h : HasDerivAt (fun t => (1 - a) * t + a * r.toFun t)
        ((1 - a) * 1 + a * deriv r.toFun t) t :=
      ((hasDerivAt_id t).const_mul _).add ((r.differentiable t).hasDerivAt.const_mul _)
    rw [h.deriv, mul_one]
    rcases eq_or_lt_of_le ha.1 with rfl | h0
    · simp
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 ha.2) (mul_pos h0 (r.deriv_pos t))
  map_add_one t := by
    rw [r.map_add_one]
    ring

/-- A bump of the time which vanishes exactly at the two ends and stays below one. -/
def middlePush (u : ℝ) : ℝ := (u * (u - 1)) ^ 2 / (1 + (u * (u - 1)) ^ 2)

/-- The bump is smooth. -/
theorem contDiff_middlePush : ContDiff ℝ ∞ middlePush :=
  ((contDiff_id.mul (contDiff_id.sub contDiff_const)).pow 2).div
    (contDiff_const.add ((contDiff_id.mul (contDiff_id.sub contDiff_const)).pow 2)) fun u => by
    positivity

/-- A height in the closed interval, pushed by the bump, is in the open one, unless the time is an
end. -/
theorem middlePush_height_mem {u h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (he : u = 0 ∨ u = 1 → h ∈ Ioo (0 : ℝ) 1) :
    middlePush u < 1 ∧ (1 - middlePush u) * h + middlePush u / 2 ∈ Ioo (0 : ℝ) 1 := by
  have h1 : middlePush u < 1 := (div_lt_one (by positivity)).2 (by linarith)
  refine ⟨h1, ?_⟩
  rcases eq_or_ne (u * (u - 1)) 0 with h0 | h0
  · have hz : middlePush u = 0 := by simp [middlePush, h0]
    rw [hz]
    simpa using he ((mul_eq_zero.1 h0).imp id sub_eq_zero.1)
  · have hp : 0 < middlePush u := by
      unfold middlePush
      have : 0 < (u * (u - 1)) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero _ h0).symm
      positivity
    constructor <;> nlinarith [hh.1, hh.2]

namespace SurfaceLink

/-- A link isotopic to one which meets every component of the thickened surface does so as
well. -/
theorem meets_of_isotopicB (P : SurfaceLink) {σ : Equiv.Perm (Fin P.n)}
    {K : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n}
    (h : (P.link.reindex σ).IsotopicB K) (x : P.S × unitInterval) :
    ∃ i t, K i t ∈ connectedComponent x := by
  obtain ⟨F, hs, h0, h1⟩ := h
  obtain ⟨i, t, hit⟩ := P.meets x
  refine ⟨σ.symm i, t, connectedComponent_eq hit ▸ ?_⟩
  have hc : Continuous fun u => F u (σ.symm i) t :=
    (hs (σ.symm i)).continuous.comp (continuous_id.prodMk continuous_const)
  refine (isPreconnected_range hc).subset_connectedComponent ⟨0, ?_⟩ ⟨1, ?_⟩
  · simp [h0]
  · simp [h1]

variable {P Q : SurfaceLink} {L L' : Canon.LinkInThickenedSurface}

/-- **An isotopy goes to an isotopy of models.**  The model of the second link lives on the
surface of the given model of the first. -/
theorem IsModelledBy.exists_isIsotopic (hP : P.IsModelledBy L) (hPQ : P.IsIsotopic Q) :
    ∃ (M : Canon.SurfaceLink L.surface) (hM : L.link.IsIsotopic M),
      Q.IsModelledBy (L.replaceLink M hM) := by
  obtain ⟨e, he, hn, hl⟩ := hP
  obtain ⟨K, hK, hK', ⟨σ, F, hF, hF0, hF1⟩, rfl⟩ := hPQ
  let lam := middlePush
  have hend : ∀ u i t, (u = 0 ∨ u = 1) → ((F u i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    rintro u i t (rfl | rfl)
    · rw [hF0]; exact P.mem_interior (σ i) t
    · rw [hF1]; exact hK i t
  have hmem : ∀ u i t,
      lam u < 1 ∧ (1 - lam u) * ((F u i t).2 : ℝ) + lam u / 2 ∈ Ioo (0 : ℝ) 1 := fun u i t =>
    middlePush_height_mem (F u i t).2.2 (hend u i t)
  let j : Fin L.link.numComponents → Fin P.n := fun i => σ.symm (Fin.cast hn.symm i)
  let Φ : Fin L.link.numComponents → ℝ × ℝ → Canon.ThickenedSurface L.surface := fun i z =>
    (e (F z.1 (j i) (2 * π * z.2)).1,
      ⟨(1 - lam z.1) * ((F z.1 (j i) (2 * π * z.2)).2 : ℝ) + lam z.1 / 2, (hmem _ _ _).2⟩)
  have hin : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (P.model.prod (𝓡∂ 1)) ∞
      fun z : ℝ × ℝ => F z.1 (j i) (2 * π * z.2) := fun i =>
    (hF (j i)).comp (contDiff_fst.contMDiff.prodMk (contDiff_const.mul contDiff_snd).contMDiff)
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) Canon.thickenedModel ∞ (Φ i) := fun i => by
    refine (e.contMDiff.comp (contMDiff_fst.comp (hin i))).prodMk (contMDiff_openUnitInterval ?_)
    refine ((((contDiff_const.sub contDiff_middlePush).comp contDiff_fst).contMDiff).mul
      (contMDiff_coe_height (contMDiff_snd.comp (hin i)))).add ?_
    exact ((contDiff_middlePush.div_const 2).comp contDiff_fst).contMDiff
  have hfam : ∀ s, Canon.IsSurfaceLinkFamily fun i t => Φ i (s, t) := by
    intro s
    have hsm : ∀ i, ContMDiff 𝓘(ℝ) Canon.thickenedModel ∞ fun t => Φ i (s, t) := fun i =>
      (hΦ i).comp (contDiff_const.prodMk contDiff_id).contMDiff
    refine ⟨hsm, fun i t => ?_, fun i t h0 => ?_, fun i k a b h => ?_⟩
    · have hper : F s (j i) (2 * π * (t + 1)) = F s (j i) (2 * π * t) := by
        rw [mul_add, mul_one]
        exact (F s).periodic _ _
      refine Prod.ext (congrArg (fun x => e x.1) hper) (Subtype.ext ?_)
      exact congrArg (fun x : P.S × unitInterval => (1 - lam s) * (x.2 : ℝ) + lam s / 2) hper
    · have hk : MDifferentiableAt 𝓘(ℝ) (P.model.prod (𝓡∂ 1))
          (fun t => F s (j i) (2 * π * t)) t :=
        (((F s).contMDiff (j i)).comp (contDiff_const.mul contDiff_id).contMDiff)
          |>.mdifferentiableAt (by simp)
      have hp : MDifferentiableAt 𝓘(ℝ) P.model (fun t => (F s (j i) (2 * π * t)).1) t :=
        mdifferentiableAt_fst.comp t hk
      have hq : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 1) (fun t => (F s (j i) (2 * π * t)).2) t :=
        mdifferentiableAt_snd.comp t hk
      have hval : ∀ z : unitInterval,
          MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) z :=
        fun z => (contMDiff_subtypeVal_Icc (n := 1) z).mdifferentiableAt one_ne_zero
      have hne := mfderiv_one_ne_zero (mfderiv_comp_const_mul_ne_zero (by positivity)
        (((F s).contMDiff (j i) _).mdifferentiableAt (by simp))
        ((F s).mfderiv_ne_zero (j i) (2 * π * t)))
      refine hne ((mfderiv_prodMk_apply_eq_zero_iff hp hq (hval _)
        (Manifold.injective_mfderiv_subtypeVal_Icc _)).2 ?_)
      have hsd := (hsm i t).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
      obtain ⟨h1, h2⟩ := (mfderiv_prodMk_apply_eq_zero_iff
        (mdifferentiableAt_fst.comp t hsd) (mdifferentiableAt_snd.comp t hsd)
        ((contMDiff_subtype_val (n := 1) _).mdifferentiableAt one_ne_zero)
        (injective_mfderiv_val_openUnitInterval _)).1 h0
      refine ⟨?_, ?_⟩
      · have hc := mfderiv_comp t (e.mdifferentiable (by simp) _) hp
        exact (e.mfderivToContinuousLinearEquiv (by simp) _).injective
          (((congrArg (fun A => A (1 : ℝ)) hc).symm.trans h1).trans (map_zero _).symm)
      · have hf : deriv (fun u => (1 - lam s) * ((F s (j i) (2 * π * u)).2 : ℝ) + lam s / 2) t =
            0 := h2
        rw [deriv_add_const, deriv_const_mul_field] at hf
        exact (mul_eq_zero.1 hf).resolve_left (sub_ne_zero.2 (hmem s (j i) 0).1.ne')
    · have h1 := e.injective (congrArg Prod.fst h :)
      have h2 : (1 - lam s) * ((F s (j i) (2 * π * a)).2 : ℝ) + lam s / 2 =
          (1 - lam s) * ((F s (j k) (2 * π * b)).2 : ℝ) + lam s / 2 :=
        congrArg (fun z : Canon.ThickenedSurface L.surface => (z.2 : ℝ)) h
      have h3 : ((F s (j i) (2 * π * a)).2 : ℝ) = (F s (j k) (2 * π * b)).2 :=
        mul_left_cancel₀ (sub_ne_zero.2 (hmem s (j i) 0).1.ne') (add_right_cancel h2)
      obtain ⟨hjk, m, hm⟩ := (F s).injective (Prod.ext h1 (Subtype.ext h3))
      refine ⟨Fin.cast_injective _ (σ.symm.injective hjk), -m,
        mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) ?_⟩
      push_cast
      linear_combination -hm
  let M : Canon.SurfaceLink L.surface :=
    ⟨P.n, _, P.isSurfaceLinkFamily_read e K hK⟩
  refine ⟨M, ⟨(finCongr hn.symm).trans σ.symm, fun _ => Canon.CircleReparam.id, Φ, hΦ, hfam,
    fun i t => ?_, fun i t => ?_⟩, e, he, rfl, fun i t => ⟨rfl, coe_openHeight (hK i _)⟩⟩
  · have hσ : σ (j i) = Fin.cast hn.symm i := σ.apply_symm_apply _
    obtain ⟨a, b⟩ := hl (Fin.cast hn.symm i) t
    rw [Fin.cast_cast, Fin.cast_eq_self] at a b
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show e (F 0 (j i) (2 * π * t)).1 = _
      rw [hF0, Knot.Link.reindex_apply, hσ, a]
    · show (1 - middlePush 0) * ((F 0 (j i) (2 * π * t)).2 : ℝ) + middlePush 0 / 2 = _
      rw [hF0, Knot.Link.reindex_apply, hσ, b]
      simp [middlePush]
  · refine Prod.ext ?_ (Subtype.ext ?_)
    · show e (F 1 (j i) (2 * π * t)).1 = e (K (j i) (2 * π * t)).1
      rw [hF1]
    · show (1 - middlePush 1) * ((F 1 (j i) (2 * π * t)).2 : ℝ) + middlePush 1 / 2 =
        (openHeight (K (j i) (2 * π * t)).2 : ℝ)
      rw [hF1, coe_openHeight (hK _ _)]
      simp [middlePush]

/-- A smooth family of links of the other part of the library, read back through a diffeomorphism of the
surfaces with period `2π`, is an isotopy. -/
theorem isotopicB_of_family (P : SurfaceLink) {T : Canon.ClosedOrientedManifold 2}
    (e : P.S ≃ₘ^∞⟮P.model, 𝓡 2⟯ T.carrier) {n : ℕ}
    {K₀ K₁ : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) n}
    (γ : Fin n → ℝ × ℝ → Canon.ThickenedSurface T)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) Canon.thickenedModel ∞ (γ i))
    (hfam : ∀ s, Canon.IsSurfaceLinkFamily fun i t => γ i (s, t))
    (h0 : ∀ i t, (K₀ i t).1 = e.symm (γ i (0, (2 * π)⁻¹ * t)).1 ∧
      ((K₀ i t).2 : ℝ) = (γ i (0, (2 * π)⁻¹ * t)).2)
    (h1 : ∀ i t, (K₁ i t).1 = e.symm (γ i (1, (2 * π)⁻¹ * t)).1 ∧
      ((K₁ i t).2 : ℝ) = (γ i (1, (2 * π)⁻¹ * t)).2) : K₀.IsotopicB K₁ := by
  have h2π : (2 * π) ≠ 0 := by positivity
  have hs : ∀ i, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) Canon.thickenedModel ∞
      fun z : ℝ × ℝ => γ i (z.1, (2 * π)⁻¹ * z.2) := fun i =>
    (hγ i).comp (contMDiff_fst.prodMk_space
      ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd))
  refine Knot.Link.isotopicB_of_cylinderFamily
    (fun i s t => e.symm (γ i (s, (2 * π)⁻¹ * t)).1)
    (fun i s t => ((γ i (s, (2 * π)⁻¹ * t)).2 : ℝ))
    (fun i => e.symm.contMDiff.comp (contMDiff_fst.comp (hs i)))
    (fun i => contMDiff_subtype_val.comp (contMDiff_snd.comp (hs i)))
    (fun i s t => (γ i (s, (2 * π)⁻¹ * t)).2.2) (fun i s t => ?_) (fun i s t hp hh => ?_)
    (fun i j s t t' hp hh => ?_) h0 h1
  · have hper : γ i (s, (2 * π)⁻¹ * (t + 2 * π)) = γ i (s, (2 * π)⁻¹ * t) := by
      rw [show (2 * π)⁻¹ * (t + 2 * π) = (2 * π)⁻¹ * t + 1 by field_simp]
      exact (hfam s).periodic i _
    rw [hper]
    exact ⟨rfl, rfl⟩
  · have hd : MDifferentiableAt 𝓘(ℝ) Canon.thickenedModel
        (fun u => γ i (s, (2 * π)⁻¹ * u)) t :=
      (((hfam s).smooth i).comp (contDiff_const.mul contDiff_id).contMDiff).mdifferentiableAt
        (by simp)
    have hne := mfderiv_one_ne_zero (mfderiv_comp_const_mul_ne_zero (t := t) (inv_ne_zero h2π)
      (((hfam s).smooth i ((2 * π)⁻¹ * t)).mdifferentiableAt (by simp))
      fun h => (hfam s).velocity_ne_zero i ((2 * π)⁻¹ * t)
        (by unfold Canon.curveVelocity; rw [h]; rfl))
    refine hne ((mfderiv_prodMk_apply_eq_zero_iff (p := fun u => (γ i (s, (2 * π)⁻¹ * u)).1)
      (q := fun u => (γ i (s, (2 * π)⁻¹ * u)).2) (mdifferentiableAt_fst.comp t hd)
      (mdifferentiableAt_snd.comp t hd)
      ((contMDiff_subtype_val (n := 1) _).mdifferentiableAt one_ne_zero)
      (injective_mfderiv_val_openUnitInterval _)).2 ⟨?_, hh⟩)
    have hc := mfderiv_comp t (e.symm.mdifferentiable (by simp) _)
      (mdifferentiableAt_fst.comp t hd :
        MDifferentiableAt 𝓘(ℝ) (𝓡 2) (fun u => (γ i (s, (2 * π)⁻¹ * u)).1) t)
    exact (e.symm.mfderivToContinuousLinearEquiv (by simp) _).injective
      (((congrArg (fun A => A (1 : ℝ)) hc).symm.trans hp).trans (map_zero _).symm)
  · obtain ⟨hij, m, hm⟩ := (hfam s).eq_imp i j _ _
      (Prod.ext (e.symm.injective hp) (Subtype.ext hh))
    refine ⟨hij, -m, ?_⟩
    field_simp at hm
    push_cast
    linear_combination -hm

/-- **An isotopy of a model comes from an isotopy of the link.** -/
theorem IsModelledBy.exists_isIsotopic_models (hP : P.IsModelledBy L)
    {M : Canon.SurfaceLink L.surface} (hM : L.link.IsIsotopic M) :
    ∃ Q : SurfaceLink, P.IsIsotopic Q ∧ Q.IsModelledBy (L.replaceLink M hM) := by
  obtain ⟨Q₀, e₀, -, hn₀, hl₀⟩ := exists_models (L.replaceLink M hM)
  obtain ⟨e, he, hn, hl⟩ := hP
  obtain ⟨ε, h, Φ, hΦ, hfam, hΦ0, hΦ1⟩ := id hM
  have hcard : P.n = M.numComponents := hn.trans (by simpa using Fintype.card_congr ε)
  let K : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n :=
    (Q₀.link.sublink ((finCongr (hcard.trans hn₀.symm)).toEmbedding)).mapDiffeo
      ((e₀.trans e.symm).prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞))
  have hKv : ∀ j t, (K j (2 * π * t)).1 = e.symm (M.curve (Fin.cast hcard j) t).1 ∧
      ((K j (2 * π * t)).2 : ℝ) = (M.curve (Fin.cast hcard j) t).2 := fun j t => by
    obtain ⟨a, b⟩ := hl₀ (Fin.cast (hcard.trans hn₀.symm) j) t
    exact ⟨congrArg e.symm a.symm, b.symm⟩
  have hKi : ∀ j t, ((K j t).2 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun j t => Q₀.mem_interior _ t
  -- component `j` of the target comes from component `ε' j` of the model of `P`
  let ε' : Fin P.n ≃ Fin L.link.numComponents := (finCongr hcard).trans ε.symm
  let σ : Equiv.Perm (Fin P.n) := ε'.trans (finCongr hn.symm)
  have hr : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let γ : Fin P.n → ℝ × ℝ → Canon.ThickenedSurface L.surface := fun j z =>
    Φ (ε' j) (Real.smoothTransition z.1,
      (reparamSegment (h (ε' j)).symm _ (hr z.1)).toFun z.2)
  have hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) Canon.thickenedModel ∞ (γ j) := fun j =>
    (hΦ (ε' j)).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
        contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        ((h (ε' j)).symm.smooth.comp contDiff_snd)))).contMDiff
  have hiso : (P.link.reindex σ).IsotopicB K := by
    refine P.isotopicB_of_family e γ hγ
      (fun s => (hfam (Real.smoothTransition s)).reparam ε'
        fun j => reparamSegment (h (ε' j)).symm _ (hr s)) (fun j t => ?_) fun j t => ?_
    all_goals have e1 : 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity) t
    · obtain ⟨a, b⟩ := hl (σ j) ((2 * π)⁻¹ * t)
      have e2 : γ j (0, (2 * π)⁻¹ * t) = L.link.curve (Fin.cast hn (σ j)) ((2 * π)⁻¹ * t) := by
        show Φ (ε' j) _ = _
        simp only [reparamSegment, Real.smoothTransition.zero, sub_zero, one_mul, zero_mul,
          add_zero]
        exact hΦ0 _ _
      rw [e1] at a b
      rw [e2, Knot.Link.reindex_apply]
      exact ⟨by rw [a, e.symm_apply_apply], b.symm⟩
    · obtain ⟨a, b⟩ := hKv j ((2 * π)⁻¹ * t)
      have e2 : γ j (1, (2 * π)⁻¹ * t) = M.curve (Fin.cast hcard j) ((2 * π)⁻¹ * t) := by
        show Φ (ε' j) _ = _
        simp only [reparamSegment, Real.smoothTransition.one, sub_self, zero_mul, one_mul,
          zero_add]
        rw [hΦ1, show ε (ε' j) = Fin.cast hcard j from ε.apply_symm_apply _]
        exact congrArg _ ((h (ε' j)).toFun_symm _)
      rw [e1] at a b
      rw [e2]
      exact ⟨a, b⟩
  refine ⟨P.withLink K hKi (P.meets_of_isotopicB hiso), ⟨K, hKi, _, ⟨σ, hiso⟩, rfl⟩, e, he,
    hcard, fun i t => ?_⟩
  obtain ⟨a, b⟩ := hKv i t
  refine ⟨?_, b.symm⟩
  show (M.curve (Fin.cast hcard i) t).1 = e (K i (2 * π * t)).1
  exact ((congrArg e a).trans (e.apply_symm_apply _)).symm

/-- Models of isotopic links are isomorphic. -/
theorem IsIsotopic.isIsomorphic_models (h : P.IsIsotopic Q) (hP : P.IsModelledBy L)
    (hQ : Q.IsModelledBy L') : L.IsIsomorphic L' := by
  obtain ⟨M, hM, hM'⟩ := hP.exists_isIsotopic h
  exact (L.isIsomorphic_replaceLink hM).trans (hM'.isIsomorphic hQ)

/-- **General position.**  Every link in a thickened surface is isotopic to one with regular
projection, which has a Gauss diagram. -/
theorem exists_isIsotopic_hasGaussDiagram (P : SurfaceLink) :
    ∃ (P' : SurfaceLink) (G : GaussDiagramB P'.n), P.IsIsotopic P' ∧ P'.HasGaussDiagram G := by
  obtain ⟨L, hL⟩ := P.exists_isModelledBy
  obtain ⟨M, G, hM, hG⟩ := L.link.exists_isIsotopic_isGaussDiagramOf
  obtain ⟨Q, hPQ, hQ⟩ := hL.exists_isIsotopic_models hM
  obtain ⟨G', hG'⟩ := (hQ.isRegular_iff.2 hG.1).exists_hasGaussDiagram
  exact ⟨Q, G', hPQ, hG'⟩

end SurfaceLink

end Virtual

end
