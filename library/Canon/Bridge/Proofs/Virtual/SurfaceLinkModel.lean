import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Isomorphism
import Canon.Virtual.StableEquivalence

/-!
# Links in thickened surfaces in the two parts of the library

`Virtual.SurfaceLink` has a surface over any model, curves of period `2π` and heights in `[0, 1]`
strictly inside; `Canon.LinkInThickenedSurface` has a surface charted over the plane, curves of
period one and heights in `(0, 1)`.

* `Virtual.SurfaceLink.IsModelledBy`: one is the other, read through an orientation preserving
  diffeomorphism of the surfaces.
* `Virtual.SurfaceLink.exists_isModelledBy`, `Virtual.SurfaceLink.exists_models`: both ways round.
* `Virtual.SurfaceLink.IsModelledBy.isIsomorphic`,
  `Virtual.SurfaceLink.IsModelledBy.isProductIsomorphic`: uniqueness both ways round.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Real Module

namespace Virtual

/-- A height in `[0, 1]` as one in `(0, 1)`, extended by `1/2` at the ends. -/
def openHeight (s : unitInterval) : Canon.openUnitInterval :=
  if h : (s : ℝ) ∈ Ioo (0 : ℝ) 1 then ⟨(s : ℝ), h⟩ else ⟨1 / 2, by norm_num⟩

/-- Strictly inside, the open height is the height. -/
theorem coe_openHeight {s : unitInterval} (h : (s : ℝ) ∈ Ioo (0 : ℝ) 1) :
    (openHeight s : ℝ) = s := by
  rw [openHeight, dif_pos h]

/-- A map into the open interval of heights is smooth when its value is. -/
theorem contMDiff_openUnitInterval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → Canon.openUnitInterval}
    (h : ContMDiff I 𝓘(ℝ) ∞ fun x => (f x : ℝ)) : ContMDiff I 𝓘(ℝ) ∞ f := fun x =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ x).1 (h x)

/-- A map into the closed interval of heights is smooth when its value is. -/
theorem contMDiff_unitInterval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → unitInterval} (h : ContMDiff I 𝓘(ℝ) ∞ fun x => (f x : ℝ)) :
    ContMDiff I (𝓡∂ 1) ∞ f := by
  have h1 := (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp_contMDiff h
    fun x => (f x).2
  rwa [show (Set.projIcc (0 : ℝ) 1 zero_le_one) ∘ (fun x => (f x : ℝ)) = f from
    funext fun x => Set.projIcc_val zero_le_one (f x)] at h1

/-- The height of a point as a real number is smooth. -/
theorem contMDiff_coe_height {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → unitInterval} (hf : ContMDiff I (𝓡∂ 1) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => (f x : ℝ) :=
  (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)).comp hf

/-- A curve through `g` with a nowhere vanishing image has nowhere vanishing velocity. -/
theorem mfderiv_ne_zero_of_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    {γ : ℝ → M} {g : M → N} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) I γ t)
    (hg : MDifferentiableAt I J g (γ t)) (h : mfderiv 𝓘(ℝ) J (g ∘ γ) t ≠ 0) :
    mfderiv 𝓘(ℝ) I γ t ≠ 0 := fun h0 => h (by
  rw [mfderiv_comp t hg hγ, h0]
  exact ContinuousLinearMap.comp_zero _)

/-- A nonzero differential of a curve is a nonzero velocity. -/
theorem mfderiv_one_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {γ : ℝ → M} {t : ℝ} (h : mfderiv 𝓘(ℝ) I γ t ≠ 0) :
    mfderiv 𝓘(ℝ) I γ t (1 : ℝ) ≠ 0 := fun h0 => h (by
  refine ContinuousLinearMap.ext_ring (R₁ := ℝ) ?_
  exact h0)

/-- A nowhere vanishing differential stays so after a change of parameter by a nonzero factor. -/
theorem mfderiv_comp_const_mul_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {γ : ℝ → M} {c : ℝ} (hc : c ≠ 0) {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ (c * t)) (h : mfderiv 𝓘(ℝ) I γ (c * t) ≠ 0) :
    mfderiv 𝓘(ℝ) I (fun s => γ (c * s)) t ≠ 0 := by
  refine fun h0 => mfderiv_one_ne_zero h ?_
  have hl : HasDerivAt (fun s : ℝ => c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
  have h1 : mfderiv 𝓘(ℝ) I (γ ∘ fun s => c * s) t (1 : ℝ) = c • mfderiv 𝓘(ℝ) I γ (c * t) (1 : ℝ) :=
    Canon.curveVelocity_comp hγ hl.differentiableAt |>.trans (by rw [hl.deriv]; rfl)
  have h2 : c • mfderiv 𝓘(ℝ) I γ (c * t) (1 : ℝ) = 0 :=
    h1.symm.trans (congrArg (fun A => A (1 : ℝ)) h0)
  exact (smul_eq_zero.1 h2).resolve_left hc

namespace SurfaceLink

/-- The oriented surface and parametrized link of `P` are those of `L`, through an orientation
preserving diffeomorphism, with the same numbering and heights and parameter `2π` times as long. -/
def IsModelledBy (P : SurfaceLink) (L : Canon.LinkInThickenedSurface) : Prop :=
  ∃ e : P.S ≃ₘ^∞⟮P.model, 𝓡 2⟯ L.surface.carrier,
    P.orientation.Preserves (Manifold.Orientation.ofOther L.surface.orientation) e ∧
    ∃ h : P.n = L.link.numComponents, ∀ i t,
      (L.link.curve (Fin.cast h i) t).1 = e (P.link i (2 * π * t)).1 ∧
        ((L.link.curve (Fin.cast h i) t).2 : ℝ) = ((P.link i (2 * π * t)).2 : ℝ)

/-- A link in the interior of a thickened surface, read through a diffeomorphism with period one,
is a family of link components of the other part of the library. -/
theorem isSurfaceLinkFamily_read (P : SurfaceLink) {T : Canon.ClosedOrientedManifold 2}
    (e : P.S ≃ₘ^∞⟮P.model, 𝓡 2⟯ T.carrier) {n : ℕ}
    (K : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) n)
    (hK : ∀ i t, ((K i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    Canon.IsSurfaceLinkFamily fun i t =>
      ((e (K i (2 * π * t)).1, openHeight (K i (2 * π * t)).2) : Canon.ThickenedSurface T) := by
  have hm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ => 2 * π * t :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hsm : ∀ i, ContMDiff 𝓘(ℝ) Canon.thickenedModel ∞ fun t =>
      ((e (K i (2 * π * t)).1, openHeight (K i (2 * π * t)).2) : Canon.ThickenedSurface T) := by
    intro i
    refine (e.contMDiff.comp (contMDiff_fst.comp ((K.contMDiff i).comp hm))).prodMk
      (contMDiff_openUnitInterval ?_)
    simp only [coe_openHeight (hK i _)]
    exact contMDiff_coe_height (contMDiff_snd.comp ((K.contMDiff i).comp hm))
  refine ⟨hsm, fun i t => ?_, fun i t => ?_, fun i j s t h => ?_⟩
  · simp only [mul_add, mul_one]
    rw [K.periodic i]
  · let g : Canon.ThickenedSurface T → P.S × unitInterval := fun p =>
      (e.symm p.1, ⟨(p.2 : ℝ), Ioo_subset_Icc_self p.2.2⟩)
    have hg : ContMDiff Canon.thickenedModel (P.model.prod (𝓡∂ 1)) ∞ g :=
      (e.symm.contMDiff.comp contMDiff_fst).prodMk
        (contMDiff_unitInterval (contMDiff_subtype_val.comp contMDiff_snd))
    refine mfderiv_one_ne_zero (mfderiv_ne_zero_of_comp ((hsm i t).mdifferentiableAt (by simp))
      ((hg _).mdifferentiableAt (by simp)) ?_)
    rw [show (g ∘ fun t => ((e (K i (2 * π * t)).1, openHeight (K i (2 * π * t)).2) :
        Canon.ThickenedSurface T)) = fun t => K i (2 * π * t) from funext fun s =>
      Prod.ext (e.symm_apply_apply _) (Subtype.ext (coe_openHeight (hK i _)))]
    exact mfderiv_comp_const_mul_ne_zero (by positivity)
      ((K.contMDiff i _).mdifferentiableAt (by simp)) (K.mfderiv_ne_zero i _)
  · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
    have hh : ((K i (2 * π * s)).2 : ℝ) = (K j (2 * π * t)).2 := by
      rw [← coe_openHeight (hK i _), ← coe_openHeight (hK j _), h2]
    obtain ⟨hij, k, hk⟩ := K.injective (Prod.ext (e.injective h1) (Subtype.ext hh))
    refine ⟨hij, -k, mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) ?_⟩
    push_cast
    linear_combination -hk

/-- Every link in a thickened surface is modelled by one of the other part of the library. -/
theorem exists_isModelledBy (P : SurfaceLink) : ∃ L, P.IsModelledBy L := by
  obtain ⟨T, e, he⟩ := P.orientation.exists_closedOrientedManifold_other P.finrank_eq
  refine ⟨⟨T, ⟨P.n, _, P.isSurfaceLinkFamily_read e P.link P.mem_interior⟩, fun x => ?_⟩,
    e, he, rfl, fun i t => ⟨rfl, coe_openHeight (P.mem_interior i _)⟩⟩
  obtain ⟨i, t, hit⟩ := P.meets (e.symm x, 0)
  refine ⟨i, t / (2 * π), ?_⟩
  have h1 := (isPreconnected_connectedComponent.image _
    (e.continuous.comp continuous_fst).continuousOn).subset_connectedComponent
    (mem_image_of_mem _ mem_connectedComponent) (mem_image_of_mem _ hit)
  simpa [Canon.SurfaceLink.shadow, mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)] using h1

/-- Every link of the other part of the library models one in a thickened surface. -/
theorem exists_models (L : Canon.LinkInThickenedSurface) :
    ∃ P : SurfaceLink, P.IsModelledBy L := by
  let c : Fin L.link.numComponents → ℝ → L.surface.carrier × unitInterval := fun i t =>
    ((L.link.curve i ((2 * π)⁻¹ * t)).1,
      ⟨((L.link.curve i ((2 * π)⁻¹ * t)).2 : ℝ), Ioo_subset_Icc_self (L.link.curve i _).2.2⟩)
  have hm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ => (2 * π)⁻¹ * t :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hc : ∀ i, ContMDiff 𝓘(ℝ) ((𝓡 2).prod (𝓡∂ 1)) ∞ (c i) := fun i =>
    (contMDiff_fst.comp ((L.link.isFamily.smooth i).comp hm)).prodMk (contMDiff_unitInterval
      (contMDiff_subtype_val.comp (contMDiff_snd.comp ((L.link.isFamily.smooth i).comp hm))))
  have h2π : (2 * π) * (2 * π)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  let K : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (L.surface.carrier × unitInterval)
      L.link.numComponents :=
    { toFun := c
      contMDiff' := hc
      periodic' := fun i t => by
        simp only [c]
        rw [show (2 * π)⁻¹ * (t + 2 * π) = (2 * π)⁻¹ * t + 1 by field_simp,
          L.link.isFamily.periodic i]
      mfderiv_ne_zero' := fun i t => by
        intro h0
        let g : L.surface.carrier × unitInterval → Canon.ThickenedSurface L.surface := fun p =>
          (p.1, openHeight p.2)
        have hg : MDifferentiableAt ((𝓡 2).prod (𝓡∂ 1)) Canon.thickenedModel g (c i t) := by
          have hopen : IsOpen {p : L.surface.carrier × unitInterval | (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1} :=
            isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)
          have hv : ContMDiffAt ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
              (fun p : L.surface.carrier × unitInterval => (openHeight p.2 : ℝ)) (c i t) := by
            refine ((contMDiff_coe_height contMDiff_snd) (c i t)).congr_of_eventuallyEq ?_
            filter_upwards [hopen.mem_nhds (L.link.curve i _).2.2] with p hp
            exact coe_openHeight hp
          have ho : ContMDiffAt ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
              (fun p : L.surface.carrier × unitInterval => openHeight p.2) (c i t) :=
            (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ _).1 hv
          exact mdifferentiableAt_fst.prodMk (ho.mdifferentiableAt (by simp))
        refine mfderiv_ne_zero_of_comp ((hc i t).mdifferentiableAt (by simp)) hg ?_ h0
        rw [show g ∘ c i = fun s => L.link.curve i ((2 * π)⁻¹ * s) from funext fun s =>
          Prod.ext rfl (Subtype.ext (coe_openHeight (L.link.curve i _).2.2))]
        exact mfderiv_comp_const_mul_ne_zero (by positivity)
          ((L.link.isFamily.smooth i _).mdifferentiableAt (by simp))
          fun h => L.link.isFamily.velocity_ne_zero i _ (congrArg (fun A => A (1 : ℝ)) h)
      injective' := fun i j s t h => by
        obtain ⟨hij, k, hk⟩ := L.link.isFamily.eq_imp i j ((2 * π)⁻¹ * s) ((2 * π)⁻¹ * t)
          (Prod.ext (congrArg Prod.fst h :) (Subtype.ext (congrArg
            (fun p => ((p.2 : unitInterval) : ℝ)) h :)))
        refine ⟨hij, -k, ?_⟩
        field_simp at hk
        push_cast
        linear_combination -hk }
  let P : SurfaceLink :=
    { E := EuclideanSpace ℝ (Fin 2)
      H := EuclideanSpace ℝ (Fin 2)
      model := 𝓡 2
      finrank_eq := finrank_euclideanSpace_fin
      S := L.surface.carrier
      orientation := Manifold.Orientation.ofOther L.surface.orientation
      n := L.link.numComponents
      link := K
      mem_interior := fun i t => (L.link.curve i _).2.2
      meets := fun x => by
        obtain ⟨i, t, hit⟩ := L.meets_component x.1
        refine ⟨i, 2 * π * t, ?_⟩
        refine (isPreconnected_connectedComponent.prod
          isPreconnected_univ).subset_connectedComponent (x := x)
          ⟨mem_connectedComponent, mem_univ _⟩ ⟨?_, mem_univ _⟩
        show (L.link.curve i ((2 * π)⁻¹ * (2 * π * t))).1 ∈ _
        rwa [inv_mul_cancel_left₀ (by positivity : (2 * π) ≠ 0)] }
  refine ⟨P, Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _, rfl,
    fun i t => ?_⟩
  show (L.link.curve i t).1 = (L.link.curve i ((2 * π)⁻¹ * (2 * π * t))).1 ∧
    ((L.link.curve i t).2 : ℝ) = (L.link.curve i ((2 * π)⁻¹ * (2 * π * t))).2
  rw [inv_mul_cancel_left₀ (by positivity : (2 * π) ≠ 0)]
  exact ⟨rfl, rfl⟩

variable {P Q : SurfaceLink} {L M : Canon.LinkInThickenedSurface}

/-- Two models of one link are isomorphic. -/
theorem IsModelledBy.isIsomorphic (hL : P.IsModelledBy L) (hM : P.IsModelledBy M) :
    L.IsIsomorphic M := by
  obtain ⟨e, he, h, hc⟩ := hL
  obtain ⟨e', he', h', hc'⟩ := hM
  refine ⟨e.symm.trans e', M.link, (Manifold.Orientation.preserves_ofOther_iff _ _ _).1
    (he.diffeomorph_symm.diffeomorph_trans he'),
    ⟨finCongr (h.symm.trans h'), fun _ => Canon.CircleReparam.id, fun i t => ?_⟩, .refl _⟩
  obtain ⟨a, b⟩ := hc (Fin.cast h.symm i) t
  obtain ⟨a', b'⟩ := hc' (Fin.cast h.symm i) t
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show (M.link.curve _ t).1 = e' (e.symm (L.link.curve i t).1)
    rw [show L.link.curve i t = L.link.curve (Fin.cast h (Fin.cast h.symm i)) t by simp, a,
      e.symm_apply_apply]
    exact a'
  · show ((M.link.curve _ t).2 : ℝ) = (L.link.curve i t).2
    rw [show L.link.curve i t = L.link.curve (Fin.cast h (Fin.cast h.symm i)) t by simp, b]
    exact b'

/-- Two links with one model differ by a diffeomorphism of product form. -/
theorem IsModelledBy.isProductIsomorphic (hP : P.IsModelledBy L) (hQ : Q.IsModelledBy L) :
    P.IsProductIsomorphic Q := by
  obtain ⟨e, he, h, hc⟩ := hP
  obtain ⟨e', he', h', hc'⟩ := hQ
  refine ⟨e.trans e'.symm, h.trans h'.symm, he.diffeomorph_trans he'.diffeomorph_symm,
    fun i t => ?_⟩
  obtain ⟨a, b⟩ := hc i (t / (2 * π))
  obtain ⟨a', b'⟩ := hc' (Fin.cast (h.trans h'.symm) i) (t / (2 * π))
  rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)] at a b a' b'
  simp only [Fin.cast_cast] at a' b'
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show _ = e'.symm (e (P.link i t).1)
    rw [← a, a', e'.symm_apply_apply]
  · exact b'.symm.trans b

end SurfaceLink

end Virtual

end
